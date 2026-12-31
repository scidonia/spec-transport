# Repository instructions

Pins: Lean `4.35.0` (`lean-toolchain`), SeaLean `cda04bf` (branch `pack-nonzero-kernel`), Zigolean `0092d21`,
LeanLLVM `dcfcb07`, Open CTT `81a77b0`
(`https://github.com/scidonia/open-ctt`) (`lakefile.toml`, `flake.lock`,
`lake-manifest.json`), mathlib `56a0058` (resolved from the locked nixpkgs
`leanPackages`), and Zig `0.17.1` (`flake.lock`).

## Build

- All Lean builds and Lean checks run on a Cloud worker, never on the
  development host. Push the branch to the session's worker; the host does not
  run `lake build`, `lake env lean` or a Lean check locally.
- On a worker: `nix develop -c lake build` builds the default `SpecTransport`
  target, which includes the LLVM adapter (`SpecTransport/Pack/LLVM.lean`), the
  Zigolean lowering bridge (`SpecTransport/Pack/ZigToLLVM.lean`), the
  C/Zig/LLVM Open CTT models and conservative extension
  (`SpecTransport/Pack/SameType.lean`) and the LLVM controls
  (`SpecTransport/Tests/LLVMControls.lean`).
- `lake update` and `lake upgrade` are never run: `lake-manifest.json` is
  committed, and the `lake` wrapper installed by the dev shell refuses both.
  Change a pin in `flake.nix`, `lakefile.toml` and
  `tools/gen-lake-manifest.sh` together and regenerate the manifest with
  `nix develop -c bash tools/gen-lake-manifest.sh`.
- Keep the resolved package graph acyclic and keep exactly one LeanLLVM copy.
  SeaLean stays free of Zigolean imports; the three language libraries stay
  free of imports from this repository. Open CTT is imported one way: only
  `SpecTransport.Core.OpenCTTBridge`, `SpecTransport.Pack.OpenCTT` and
  `SpecTransport.Pack.SameType` import it, and its core has no package
  dependencies and imports no SpecTransport, SeaLean, Zigolean or LeanLLVM
  module. `SpecTransport.Pack.LLVM` imports no Open CTT, SeaLean or Zigolean
  module; `SpecTransport.Pack.ZigToLLVM` imports no Open CTT or SeaLean module.
  No second `Same` is defined in this repository.

## Allowed axioms

Every theorem in this repository may depend only on `propext`,
`Classical.choice`, and `Quot.sound`. `sorryAx` is not allowed. Any further
axiom must be recorded here before it is used, and every theorem gets
`#print axioms` evidence.

## Tests

- Repository-wide shell checks belong in tracked bash scenarios under
  `tools/checks/` and `tests/checks/`, run with plain `bash`; module-local
  checks live beside the module that owns them. The current Lean controls
  (`Negative.lean`, `Counterexamples.lean`, `LLVMControls.lean`) and axiom
  census are under `SpecTransport/Tests/`. `Tests/Axioms.lean` covers C1–C69
  (C52 is audit evidence with no theorem declaration) and must report no
  `sorryAx`. A scenario may invoke `nix develop --offline` on a worker.
- Scenario files are contracts: an implementer does not edit one to make it
  pass.

## Scope

This repository owns language-independent interfaces, adapters, graph laws and
experiments. Reusable facts about a language stay beside the semantics that
makes them true in that language repository; cross-language obligations and
artefact receipts live here. Every accepted candidate is bound to exact bytes
and a named theorem; a model-only proof is labelled as such.

The LLVM integration covers the LeanLLVM adapter, the Zigolean lowering bridge,
the LLVM Open CTT model and conservative extension, and the LLVM controls. It
works over the pinned LeanLLVM Nat-addressed model; supporting the full
`PackDomain` there is not a 64-bit ABI claim. Strict textual IR/Clang
validation, independent optimisation, executable client reuse, native execution
and performance, and heterogeneous resource formation remain deferred;
`Pack/CToZig.lean` and `Pack/Diamond.lean` stay docstring-only skeletons.
