# spec-transport

A graph of verified specification translations across C, Zig and LLVM.

The repository carries the language-independent interfaces, adapters, graph laws
and experiments for taking a proved contract from one language model to another,
checking an untrusted candidate implementation against the transported contract,
and reusing one client proof across the accepted implementations.

The initial experiment is `packNonzero`: a byte-compaction procedure whose C,
Zig and LLVM models are connected by a common public contract. The handoff that
states the programme and its order of work is
[`docs/scidonia-spec-transport-handoff.md`](docs/scidonia-spec-transport-handoff.md).

## Pinned dependencies

| Repository | Revision | Role |
| --- | --- | --- |
| [scidonia/Sealean](https://github.com/scidonia/Sealean) | `68cae87f3ee5b70c1496496353f733e78c56fa70` | C syntax, parsing, execution, memory, contracts |
| [scidonia/zigolean](https://github.com/scidonia/zigolean) | `0092d2110362f4f168e01266a33868613e96b864` | Zig syntax, slices, contracts and lowering |
| [scidonia/lean-llvm](https://github.com/scidonia/lean-llvm) | `dcfcb07491d200cde9179b59e044a0f49a3db722` | LLVM parsing, memory-aware execution and refinement |
| `leanprover-community/mathlib4` | `56a005855ea17e0b0958f73ec801ae140b0a1679` | LeanLLVM dependency |

The three language repositories pin Lean `4.35.0`. `lakefile.toml` and
`lake-manifest.json` resolve exactly one copy of LeanLLVM, at Zigolean's
inspected pin `dcfcb07`. `flake.nix` supplies the Lean toolchain, mathlib and
LeanLLVM's transitive Lean requires from the locked nixpkgs `leanPackages` set,
plus the pinned SeaLean and Zigolean sources; every package is materialised into
a writable user cache so Lake can build outside the Nix store. `lake update` and
`lake upgrade` are refused by the shell's `lake` wrapper; change a pin in
`flake.nix`, `lakefile.toml` and `tools/gen-lake-manifest.sh` together and
regenerate the manifest with `tools/gen-lake-manifest.sh`.

## Build and replay

All Lean builds run on a Cloud worker, never on the development host. From the
repository root on a worker:

```bash
nix develop -c lake build
```

The default target is `SpecTransport`, which imports `SpecTransport.Smoke` —
the dependency smoke module importing `Sealean.External`,
`Zigolean.Theory.Source.Contracts.PackNonzero`, `Zigolean.Lowering.Pack.Loop`,
`Zigolean.Lowering.Pack.Compose` and `LeanLLVM.Refinement.Relation`. Proof
modules added by later slices join the same library target.

Regenerate the committed manifest inside the dev shell when a dependency pin
changes:

```bash
nix develop -c bash tools/gen-lake-manifest.sh
```

The manifest generator is deterministic, needs no network, and reads
`SPEC_TRANSPORT_LEANLLVM_SRC`, which the dev shell sets to the cleaned LeanLLVM
pin source.

## Trust boundary inventory

The dependency re-validation recorded so far; each line names what is trusted
by the existing sibling proof and where the boundary is:

- **SeaLean C frontend.** `importCandidate` parses, translates and type-checks
  the admitted C text; the kernel checks the emitted source term's typing and
  the proved contract, not correspondence to a C compiler. The C text-to-term
  binding is trusted front-end work.
- **Zigolean source kernel.** `packNonzeroCore` is a literal elaborated core
  term with spans; `packNonzero_triple` and `packNonzero_satisfied` prove the
  term, so a changed body needs its own evidence. Zigolean's lowering of that
  exact term is proved by `pack_lower` and `pack_lower_satisfies`.
- **LeanLLVM parser.** The inspected `LeanLLVM.Parser` accepts and drops
  `add`/`sub`/`mul`/`shl` `nuw`/`nsw` flags, `inbounds` and `!tbaa`
  attachments, and some function/return attributes. A proof over the imported
  IR therefore carries a superset of the source text's defined inputs; strict
  validation is a later milestone and no claim rests on the dropped flags.
- **No external calls, no compiler-correctness claim.** The first contracts are
  over the native models' executions. Clang, Zig compilers, the linker and
  machine code remain outside the first result; every accepted candidate gets
  an explicit artefact-to-term binding and a receipt.

## License

Apache License 2.0. See [`LICENSE`](LICENSE).
