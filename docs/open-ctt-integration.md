# Open CTT integration record

This record fixes the interface, ownership, revisions, and remaining assumptions
for the one-way integration of the Open CTT generic theory into `spec-transport`.

## Revisions

- Open CTT: `https://github.com/scidonia/open-ctt`, branch `main`, commit
  `81a77b0b377c84e3799e0b4bde0689983f2b2d94`, Lean `4.35.0`.
  The core builds alone with `lake build`; its `lake-manifest.json` has no
  package dependencies.
- SpecTransport: integration snapshot `32b2e8433c213aee7533cf8f1a226cb0b3827467`,
  with Lean `4.35.0`; this cleanup lands in the record commit, and the
  integrated default target builds with Open CTT pinned at the revision above.
- Existing language pins are unchanged: SeaLean `cda04bf0f36f3baa78bd4dd81abe4176e46149ba`,
  Zigolean `0092d2110362f4f168e01266a33868613e96b864`, LeanLLVM
  `dcfcb07491d200cde9179b59e044a0f49a3db722`, mathlib
  `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## One-way imports and ownership

- Open CTT owns abstract realisation with single-valuedness, `Same`, symmetry,
  transitivity, the tagged PER, support, exact intermediate-language
  factorisation, and the finite counterexamples `KeepClear` and
  `Booleans`.
- SpecTransport owns operational definitions, `Covers`, `ReturnsOfTotal`,
  neutral C/Zig decoders, both correspondence directions, native C/Zig
  instances, concrete negative tests, and future LLVM integration.
- `SpecTransport.Core.OpenCTTBridge` and `SpecTransport.Pack.OpenCTT` are the
  only generic modules importing Open CTT. The Open CTT core imports no
  SpecTransport, SeaLean, Zigolean, or LeanLLVM module. No second `Same` is
  defined in SpecTransport.

## Agreed interface

The shared carrier at an admitted domain `D : X → Prop` is

```lean
abbrev Behaviour (X Y : Type) (D : X → Prop) : Type := {x : X // D x} → Y
```

A native operational language model `L : LanguageModel X Y S M O` contributes an
Open CTT model by

```lean
openModelOf L D hcov hret : OpenCTT.Model (Behaviour X Y D)
-- Prog := M
-- realises := RealisesOn L D
-- unique := realisesOn_unique L D _ hcov hret
```

where `hcov : ∀ x, D x → ∃ s, L.represent x s` and
`hret : ReturnsOfTotal L`. `Realises` is the domain-restricted relation
`RealisesOn` (`realises_iff_realisesOn`). `OpenCTT.Same` is ordinary existence
of a common realised function; uniqueness is retained separately in
`realisesOn_unique`, `common_realises_unique`, and
`agree_iff_exists_unique_common_realises`.

The operational agreement relation `Agree L₁ L₂ D m₁ m₂` is defined independently
as the cross-run condition over represented starts and returning outcomes, never
through a common realiser. It is definitionally `Validated` at that domain:
`agree_iff_validated : Agree L₁ L₂ spec.domain m₁ m₂ ↔ Validated L₁ L₂ spec m₁ m₂`.
The main correspondence results are:

- `Agree L₁ L₂ D m₁ m₂ ↔ ∃ f, RealisesOn L₁ D m₁ f ∧ RealisesOn L₂ D m₂ f ∧
  ∀ g, RealisesOn L₁ D m₁ g ∧ RealisesOn L₂ D m₂ g → g = f`, under coverage on
  both sides and `ReturnsOfTotal` on both sides
  (`agree_iff_exists_unique_common_realises`). The proof chooses representatives
  and returning outcomes per input and pairs arbitrary runs with the fixed
  opposite run; it uses `Classical.choice` only for existence, not extraction.
- `RealisesOn L₁ D m₁ f → (Agree L₁ L₂ D m₁ m₂ ↔ RealisesOn L₂ D m₂ f)`
  (`realisesOn_agree_iff`), requiring coverage and return existence on the source
  side only.
- `OpenCTT.Same (openModelOf L₁ D …) (openModelOf L₂ D …) m₁ m₂ ↔ Agree L₁ L₂ D m₁ m₂`
  (`openCTT_same_iff_agree`), `OpenCTT.Same` against `Validated`
  (`openCTT_same_iff_validated`), transitivity of `Agree` (`agree_trans`,
  proved by instantiating `OpenCTT.same_trans` through `openCTT_same_iff_agree`),
  and `OpenCTT.Supports (openModelOf L D …) f ↔ ∃ m, RealisesOn L D m f`
  (`openCTT_supports_iff`).

C and Zig instantiate the same interface on `PackDomain`:
`SpecTransport.Pack.cOpenModel` and `zigOpenModel` share `PackBehaviour`;
`pack_c_zig_agree`, `pack_c_zig_same`, `pack_taggedPER_c_mem_iff`, and
`zig_realises_of_c_agree` record the C/Zig agreement, heterogeneous equality,
PER membership, and source-anchored recovery of the Zig certificate from the C
certificate plus agreement.

## Neutral observation and frames

`SpecTransport.Pack.cPackNeutralDecode` and `zigNeutralDecode` decode the common
observation `(k, x', d')` from the actual return value and final buffers, using
the caller's block/slice identities, offsets and extents, the actual count width
and signedness (`k < 2^64`), readability/initialisation checks, and the permitted
frame. Neither decoder nor its uniqueness proof mentions `retained`, `countNZ`,
`nthNZ`, or `packF`; the pack-specific equations occur only in the equivalence
and realisation proofs.

The old pack-specific relations are preserved as `cPackPackDecode` and
`zigPackDecode`. `cPackNeutralDecode_iff_pack` and `zigNeutralDecode_iff_pack`
identify them with the neutral relation plus `y = packF p` (unconditionally for C;
under `PackDomain p` and `zigRepresent p s` for Zig).
`cPack_neutral_observation_eq_packF` and
`zig_neutral_observation_eq_packF` derive `packF` from a neutral observation plus
the upstream postcondition. `cPack_covers`/`zigPack_covers` and
`cPack_realises`/`zig_control_realises` keep their original statements on the
same `PackDomain`, including the empty buffer.

Frame strengths differ and are not claimed equal:

- C's `Sealean.Contracts.agreesOutside m m' (Footprint.range db doff cap)` only
  equates `cell?` reads outside the destination footprint; it does not constrain
  other blocks' metadata, writability, or `Mem.next`. Source preservation and the
  final buffer values are established by `cPackPost`.
- Zig's frame is exact `Heap.lookup` equality for every allocation other than
  the source and destination, which records the whole `Alloc` record.
- C `Offset` is `Nat` and may be zero; `cPackPre` enforces nonzero distinct block
  ids, and the neutral decoder preserves the caller offsets as given.

Initial source/destination bytes are pinned by representation (`cPackRepresent`
and `zigRepresent`), and the algorithm's count/retained-prefix equations are
proved in realisation, not built into the decoders.

## Negative controls and second behaviour

- `SpecTransport.Tests.noCopyModel`/`noCopySpec` is a second behaviour over the
  same neutral observation format: programs return `(0, p.1, p.2)` and leave the
  destination untouched. `no_copy_second_behaviour` and
  `zero_no_copy_counterexample` show neutral agreement while `packF` fails on a
  nonzero input.
- `reversed_prefix_observation_counterexample` separates the ordered observation
  from count and byte-sum equality.
- `missing_middle_state_vacuity` uses the legal empty buffer `([], [])` and an
  unrepresented middle model to show cross-run agreement becomes vacuous without
  coverage.
- `safety_without_returns_uniqueness_failure` shows a model with safety but no
  returning outcome admits distinct `RealisesOn` functions.
- `domain_restricted_equality_failure` separates agreement on an admitted
  subtype from unrestricted function equality.
- `SpecTransport.openCTT_shared_behaviour_absent_in_zig` reuses Open CTT's
  `KeepClear` model: C and LLVM share `clear` while Zig implements only `keep`;
  completed triangles still commute, but the endpoint equality has no Zig
  witness. No native LLVM model is built in this revision.

## Trust boundary and replay

- C text-to-term translation remains the trusted candidate command in SeaLean
  (`Sealean.C.Source.cPackProgram`); the C adapter cites
  `Sealean.C.Source.cPack_result`, `cPackPre`, and `cPackPost`.
- The Zig adapter concerns the fixed checked control term
  `Zigolean.Theory.Source.packNonzeroCore`; it does not certify fresh Zig output.
- Native LLVM model integration and strict Clang-produced C→LLVM validation
  remain outside this result; `Pack/CToZig.lean` and `Pack/Diamond.lean` are
  docstring-only skeletons naming the deferred two-route path agreement
  (`pack_paths_agree`, `pack_candidates_agree`) and combined graph law, and
  claim nothing.
- `SpecTransport.Tests.Axioms` prints the assumption census for all C1–C51
  theorems and cited SeaLean/Open CTT declarations. All rows use only
  `propext`, `Classical.choice`, and `Quot.sound` (or no axioms), with no
  `sorryAx`.

Replay on a Cloud worker from the repository root:

```bash
nix develop -c lake build SpecTransport
nix develop -c lake build SpecTransport.Core.Correspondence
nix develop -c bash tools/gen-lake-manifest.sh
```

`SpecTransport.Core.Correspondence` imports only `SpecTransport.Core.Interface`
and builds without Open CTT, SeaLean, Zigolean, or LeanLLVM. The Open CTT core
builds alone (`lake build` in its checkout, 9 jobs). Full replay requires the
pinned Open CTT source and the existing language pins; the manifest is generated
by `tools/gen-lake-manifest.sh`, never by `lake update`.
