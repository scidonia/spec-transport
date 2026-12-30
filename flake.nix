{
  description = "spec-transport — a graph of verified specification translations across C, Zig and LLVM";

  inputs = {
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

    sealean = {
      url = "github:scidonia/sealean/cda04bf0f36f3baa78bd4dd81abe4176e46149ba";
      flake = false;
    };
    zigolean = {
      url = "github:scidonia/zigolean/0092d2110362f4f168e01266a33868613e96b864";
      flake = false;
    };
    leanllvm = {
      url = "github:scidonia/lean-llvm/dcfcb07491d200cde9179b59e044a0f49a3db722";
      flake = false;
    };
    openctt = {
      url = "github:scidonia/open-ctt/81a77b0b377c84e3799e0b4bde0689983f2b2d94";
      flake = false;
    };
  };

  outputs =
    { self, nixpkgs, sealean, zigolean, leanllvm, openctt }:
    let
      lib = nixpkgs.lib;
      systems = [ "x86_64-linux" "aarch64-linux" ];
      forAllSystems = f: lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});

      sealeanRev = "cda04bf0f36f3baa78bd4dd81abe4176e46149ba";
      zigoleanRev = "0092d2110362f4f168e01266a33868613e96b864";
      leanllvmRev = "dcfcb07491d200cde9179b59e044a0f49a3db722";
      opencttRev = "81a77b0b377c84e3799e0b4bde0689983f2b2d94";

      # The toolchain and mathlib come from nixpkgs' `leanPackages` set, not
      # from Lake's fetch: a checkout elaborates this project's modules and
      # nothing else. The set's own `lean4` is the one whose Lake treats a
      # `/nix/store` package directory as up to date (`pkgs.lean4` does not
      # carry that patch), and its mathlib is the revision `lakefile.toml`
      # pins, which is tag `v4.35.0` of `leanprover-community/mathlib4`.
      mkLeanEnv =
        pkgs:
        let
          leanPackages = pkgs.leanPackages;
          lean = leanPackages.lean4;
          mathlib = leanPackages.mathlib;
          leanDeps = mathlib.passthru.allLeanDeps;

          # LeanLLVM dcfcb07 committed two Emacs artifacts: `LeanLLVM/.#Semantics.lean`
          # is a dangling symlink and `LeanLLVM/#Semantics.lean#` is an autosave
          # file. Lake's manifest v1.3.0 path copy (copyDirAll) fails on the
          # dangling symlink, so the tree Lake sees is a cleaned copy of the
          # pinned source.
          leanllvmSrc = pkgs.runCommand "leanllvm-${leanllvmRev}-src" { } ''
            mkdir -p $out
            cp -a ${leanllvm}/. $out/
            chmod -R u+w $out
            find $out \( -name '.#*' -o -name '#*#' \) -print -delete
          '';

          # The package list in lake-manifest.json order: the four pinned
          # repositories first, then mathlib and its requires. nixpkgs'
          # `leanPackages` set exposes the transitive Lean packages through
          # `mathlib.passthru.allLeanDeps`, each carrying its own package name.
          packageSources =
            [
              { name = "LeanLLVM"; dir = "${leanllvmSrc}"; }
              { name = "Sealean"; dir = "${sealean}"; }
              { name = "Zigolean"; dir = "${zigolean}"; }
              { name = "OpenCTT"; dir = "${openctt}"; }
              { name = "mathlib"; dir = "${mathlib}"; }
            ]
            ++ map (dep: {
              name = dep.passthru.lakePackageName;
              dir = "${dep}";
            }) leanDeps;

          # Lake writes the C objects it needs for linking an executable into
          # each package's own `.lake/build/ir`, and compiles package modules
          # under each package's directory. A package used straight from the
          # read-only store cannot receive those writes, so every package
          # source is copied into a writable cache under `$XDG_CACHE_HOME`.
          # The copy is a reflink where the filesystem supports one, a store
          # path already materialised is reused, and directories for packages
          # this project no longer uses are pruned.
          allDeps = map (p: p.dir) packageSources;
          overrides = pkgs.writeShellApplication {
            name = "spec-transport-overrides";
            runtimeInputs = [ pkgs.coreutils pkgs.util-linux ];
            text = ''
              cache="''${XDG_CACHE_HOME:-$HOME/.cache}/spec-transport/packages"
              mkdir -p "$cache/stamps"
              exec 9>"$cache/.lock"
              flock 9

              keep=" "
              ${lib.concatMapStringsSep "\n" (
                dep:
                let
                  store = "${dep}";
                in
                ''
                  dir="$cache/$(basename "${store}")"
                  keep="$keep $(basename "${store}") "
                  if [ ! -f "$cache/stamps/$(basename "${store}")" ] \
                    || [ "$(cat "$cache/stamps/$(basename "${store}")")" != "${store}" ]; then
                    rm -rf "$dir"
                    cp -r --reflink=auto "${store}" "$dir"
                    chmod -R u+w "$dir"
                    printf '%s\n' "${store}" > "$cache/stamps/$(basename "${store}")"
                  fi
                ''
              ) allDeps}

              # `stamps/` sits inside the cache it records. Pruning it with the
              # package directories would drop every stamp on each invocation,
              # so the next run would re-copy every package and reset the
              # mtimes Lake's staleness check reads, redoing build work that
              # nothing changed.
              for entry in "$cache"/*/; do
                [ -d "$entry" ] || continue
                case "$(basename "$entry")" in
                  stamps) continue ;;
                esac
                case "$keep" in
                  *" $(basename "$entry") "*) ;;
                  *) rm -rf "$entry" ;;
                esac
              done

              json="$cache/overrides.json"
              tmp="$json.tmp.$$"
              {
                printf '{"schemaVersion":"1.2.0","packages":['
                sep=""
                ${lib.concatMapStringsSep "\n" (
                  p:
                  ''
                    printf '%s{"type":"path","name":"${p.name}","inherited":false,"dir":"%s"}' \
                      "$sep" "$cache/$(basename "${p.dir}")"
                    sep=,
                  ''
                ) packageSources}
                printf ']}'
              } > "$tmp"
              mv "$tmp" "$json"
              printf '%s\n' "$json"
            '';
          };

          # `--packages` is a global Lake option, so one wrapper covers `build`,
          # `exe`, `env` and the rest of the surface the repository uses.
          # `lake update` and `lake upgrade` are refused because the manifest
          # is committed and every build resolves from pinned sources.
          lakeWrapped = pkgs.writeShellScriptBin "lake" ''
            for arg in "$@"; do
              case "$arg" in
                update | upgrade)
                  echo "lake: refusing '$arg': lake-manifest.json is committed and builds resolve from pinned sources" >&2
                  exit 2
                  ;;
              esac
            done
            case "''${1:-}" in
              --version | --help | -h) exec ${lean}/bin/lake "$@" ;;
            esac
            export GIT_TERMINAL_PROMPT=0
            exec ${lean}/bin/lake --packages=$(${overrides}/bin/spec-transport-overrides) "$@"
          '';
        in
        { lake = lakeWrapped; inherit lean mathlib leanDeps overrides leanllvmSrc; };
    in
    {
      pins =
        let
          pkgs = nixpkgs.legacyPackages.x86_64-linux;
        in
        {
          leanVersion = pkgs.leanPackages.lean4.version;
          zigVersion = pkgs.zig.version;
          sealeanRev = sealeanRev;
          zigoleanRev = zigoleanRev;
          leanllvmRev = leanllvmRev;
          opencttRev = opencttRev;
          mathlibRev = "56a005855ea17e0b0958f73ec801ae140b0a1679";
        };

      devShells = forAllSystems (
        pkgs:
        let
          env = mkLeanEnv pkgs;
          llvm = pkgs.llvmPackages;
        in
        {
          default = pkgs.mkShell {
            name = "spec-transport";

            packages = [
              env.lean
              env.mathlib
            ]
            ++ env.leanDeps
            ++ [
              env.lake
              pkgs.git
              pkgs.coreutils
              pkgs.file
              pkgs.binutils
              pkgs.gnugrep
              pkgs.gnused
              pkgs.gawk
              pkgs.jq
              pkgs.zstd
              pkgs.zig
              llvm.llvm
              llvm.clang
              pkgs.python3
            ];

            shellHook = ''
              unset -f lake lean
              # The wrapper takes precedence over the toolchain's own `lake`, and
              # Lake's own caches are off: the store packages are the only source
              # of dependency artifacts.
              export PATH=${env.lake}/bin:$PATH
              export LAKE_NO_CACHE=1
              export CC=leanc
              export SPEC_TRANSPORT_LEANLLVM_SRC=${env.leanllvmSrc}
              printf 'spec-transport: %s\n' "$(lean --version)"
            '';
          };
        }
      );

      packages = forAllSystems (pkgs: {
        default = self.devShells.${pkgs.system}.default;
        inherit (mkLeanEnv pkgs) lake;
      });
    };
}
