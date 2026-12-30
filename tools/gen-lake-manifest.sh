#!/usr/bin/env bash
# Derive the repository's lake-manifest.json from the pinned LeanLLVM source.
#
# The tree given by SPEC_TRANSPORT_LEANLLVM_SRC (the cleaned copy of the
# LeanLLVM input at its pinned revision) carries LeanLLVM's own manifest:
# mathlib at its pinned revision plus mathlib's eight requires. That manifest
# does not list LeanLLVM itself or the other pinned repositories, so this
# script prepends the four git entries the root package requires and writes the
# result at the repository root.
#
# The output is deterministic and needs no network and no `lake update`: every
# build resolves the packages through the flake's path override, and this
# manifest is what makes Lake use the override instead of auto-updating.

set -euo pipefail

SEALEAN_REV=cda04bf0f36f3baa78bd4dd81abe4176e46149ba
ZIGOLEAN_REV=0092d2110362f4f168e01266a33868613e96b864
LEANLLVM_REV=dcfcb07491d200cde9179b59e044a0f49a3db722
OPENCTT_REV=81a77b0b377c84e3799e0b4bde0689983f2b2d94

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
src=${SPEC_TRANSPORT_LEANLLVM_SRC:-}

if [ -z "$src" ]; then
  echo "gen-lake-manifest: SPEC_TRANSPORT_LEANLLVM_SRC is not set; run this inside the dev shell" >&2
  exit 1
fi
if [ ! -f "$src/lake-manifest.json" ]; then
  echo "gen-lake-manifest: $src/lake-manifest.json does not exist" >&2
  exit 1
fi

out=$root/lake-manifest.json
tmp=$(mktemp "$root/.lake-manifest.XXXXXX")
trap 'rm -f "$tmp"' EXIT

jq --arg sealean "$SEALEAN_REV" --arg zigolean "$ZIGOLEAN_REV" --arg leanllvm "$LEANLLVM_REV" --arg openctt "$OPENCTT_REV" '
  {
    version: .version,
    packagesDir: ".lake/packages",
    packages: [
      {
        name: "LeanLLVM",
        scope: "scidonia",
        type: "git",
        subDir: null,
        url: "https://github.com/scidonia/lean-llvm",
        rev: $leanllvm,
        manifestFile: "lake-manifest.json",
        inputRev: $leanllvm,
        inherited: false,
        configFile: "lakefile.toml"
      },
      {
        name: "Sealean",
        scope: "scidonia",
        type: "git",
        subDir: null,
        url: "https://github.com/scidonia/Sealean",
        rev: $sealean,
        manifestFile: "lake-manifest.json",
        inputRev: $sealean,
        inherited: false,
        configFile: "lakefile.toml"
      },
      {
        name: "Zigolean",
        scope: "scidonia",
        type: "git",
        subDir: null,
        url: "https://github.com/scidonia/zigolean",
        rev: $zigolean,
        manifestFile: "lake-manifest.json",
        inputRev: $zigolean,
        inherited: false,
        configFile: "lakefile.toml"
      },
      {
        name: "OpenCTT",
        scope: "scidonia",
        type: "git",
        subDir: null,
        url: "https://github.com/scidonia/open-ctt",
        rev: $openctt,
        manifestFile: "lake-manifest.json",
        inputRev: $openctt,
        inherited: false,
        configFile: "lakefile.toml"
      }
    ] + .packages,
    name: .name,
    lakeDir: .lakeDir
  }
' "$src/lake-manifest.json" > "$tmp"

mv "$tmp" "$out"

printf 'gen-lake-manifest: wrote %s with %s packages\n' \
  "$out" "$(jq '.packages | length' "$out")"
jq -r '.packages[].name' "$out"
