# Open CTT integration record

This record fixes the interface, ownership, revisions, and remaining assumptions
for the one-way integration of the Open CTT generic theory into `spec-transport`.

## Revisions

- Open CTT: `https://github.com/scidonia/open-ctt`, branch `main`, commit
  `81a77b0b377c84e3799e0b4bde0689983f2b2d94`, Lean `4.35.0`.
  The core builds alone with `lake build`; its `lake-manifest.json` has no
  package dependencies.
- SpecTransport: LLVM integration snapshot
  `e6b1f0028d27b0ff87d0f1a7fe2c263ad8877fb5`, with Lean `4.35.0`, building on
  the C/Zig integration at `e3daadd690b3c9117e2dab782a34df0229c9ff61`; the
  integrated default target builds with Open CTT pinned at the revision above.
- L0 revalidation at base `e3daadd690b3c9117e2dab782a34df0229c9ff61`:
  `nix develop -c lake build SpecTransport` completed 97 jobs,
  `nix develop -c lake build SpecTransport.Core.Correspondence` completed 3
  jobs, and the `Tests/Axioms.lean` census reported no axiom outside `propext`,
  `Classical.choice` and `Quot.sound` and no `sorryAx` (0 disallowed axioms).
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
  neutral C/Zig/LLVM decoders, both correspondence directions, native C/Zig
  instances, the LLVM adapter and Zigolean lowering bridge, the conservative
  extension and same-type results, concrete negative tests, and the deferred
  gates listed below.
- `SpecTransport.Core.OpenCTTBridge`, `SpecTransport.Pack.OpenCTT` and
  `SpecTransport.Pack.SameType` are the only generic modules importing Open CTT
  (`OpenCTT.Core.Realisation` and `OpenCTT.Core.Support`, plus
  `OpenCTT.Core.Extension` in `SameType`). `SpecTransport.Pack.LLVM` and
  `SpecTransport.Pack.ZigToLLVM` import no Open CTT module, and
  `SpecTransport.Pack.LLVM` imports no SeaLean or Zigolean module. The Open CTT
  core imports no SpecTransport, SeaLean, Zigolean, or LeanLLVM module. No
  second `Same` is defined in SpecTransport.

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

C, Zig and LLVM instantiate the same interface on `PackDomain`:
`SpecTransport.Pack.cOpenModel`, `zigOpenModel` and `llvmOpenModel` share
`PackBehaviour`; `pack_c_zig_agree`, `pack_c_zig_same`,
`pack_taggedPER_c_mem_iff`, and `zig_realises_of_c_agree` record the C/Zig
agreement, heterogeneous equality, PER membership, and source-anchored recovery
of the Zig certificate from the C certificate plus agreement. `llvmOpenModel`,
`packFamilyLLVM`, `packFamilyLLVMIncl`, `llvm_zig_agree`, `pack_zig_llvm_same`,
`pack_c_llvm_same_and_agree`, `packFamilyLLVM_preserves_old`,
`packFamilyLLVM_llvm_mem_iff`, `pack_three_language_relation` and
`llvm_no_copy_tagged_and_distinct` are in `SpecTransport.Pack.SameType` and are
described below.

## LLVM adapter, lowering bridge and same-type results

### Model boundary and domain placement

`SpecTransport/Pack/LLVM.lean` adapts the pinned LeanLLVM model at `dcfcb07`.
That model's memory is `List (Nat × UInt8)` and its pointers are
`Value.ptr (addr : Nat)`, so addresses are unbounded natural numbers. The
adapter defines `LLVMState`, `LLVMOutcome`, the four-argument `llvmArgs` layout,
the input relation `llvmRepresent` (two distinct, byte-disjoint base addresses
and initial source and destination `readBytes` windows), `llvmNeutralDecode`,
`llvmTotalSafe`, `llvmReturns` and `llvmPackModel`.

Domain placement D1 keeps the existing `PackDomain`: for any admitted input,
source base `1` and destination base `2 + p.1.length` are distinct and their
byte ranges are disjoint in the Nat-addressed model, including empty buffers.
`llvmPack_covers` proves coverage of the whole `PackDomain` this way. This is a
model-level abstract-address result, not a 64-bit ABI claim: it does not
establish that a native machine can place two objects whose lengths sum to or
exceed `2^64`. A later native-ABI gate would need its own narrower predicate and
restated common type.

### Neutral decoder, total safety and returns

`llvmNeutralDecode p s o y` requires distinct, byte-disjoint base addresses
determined by the entry arguments, the initial source and destination windows,
`y.1 < 2^64`, the returned value `some (.int 64 (BitVec.ofNat 64 y.1))`, final
source and destination windows of the caller lengths, and exact preservation of
every byte outside the destination window. Neither it nor
`llvmNeutralDecode_unique` mentions `packF`, `retained`, `countNZ` or `nthNZ`;
the pack-specific equation appears only in the lowering bridge.

`llvmTotalSafe` requires a finite normal `.ret (some v) m` at some fuel and
forbids every other outcome at every fuel, excluding `.ub`, a failed
instruction and a divergent run. `llvmReturns` is any finite returning outcome,
and `llvmPack_returnsOfTotal` derives return existence directly from
`llvmTotalSafe`.

### Zigolean lowering bridge

`SpecTransport/Pack/ZigToLLVM.lean` applies Zigolean's lowering results to the
exact `packNonzeroCore` term: the upstream identity theorem
`pack_lower : lower packNonzeroCore = .ok emittedPack` names the lowered
function, `pack_satisfies : Satisfies noCalls emittedPack liftedPackContract`
is the satisfaction theorem applied, and `pack_lower_satisfies` is the generic
packaging. The module proves `llvmRepresent_of_placed` (a
`Placed` heap and `packArgs` give `llvmRepresent`, with distinct placement bases
for the two allocation ids), `llvm_neutralDecode_of_PackFinished`
(`PackFinished` gives the neutral decode of `packF p` on `PackDomain`), and
`llvmPack_realises`, which builds `PackPreState` from `llvmRepresent` and
derives `llvmPackModel.Realises packSpec emittedPack`. `llvmPack_witness`
records a fuel-15 run on `([7,0,9], [40,41,42,43])` returning count `2` with
destination `[7,9,42,43]`, and a fuel-3 run on `([], [])` returning count `0`.
The theorem concerns Zigolean's lowering of that exact term; a changed Zig body
needs its own lowering evidence.

### Same-type equality, conservative extension and no-copy control

`llvmOpenModel : OpenCTT.Model PackBehaviour` is
`openModelOf llvmPackModel PackDomain llvmPack_covers llvmPack_returnsOfTotal`.
`packFamilyLLVM : (Fin 2 ⊕ Fin 1) → OpenCTT.Model PackBehaviour` extends the
unchanged `packFamily : Fin 2 → OpenCTT.Model PackBehaviour` with the LLVM model
via `OpenCTT.extendFamily`; `packFamilyLLVMIncl` includes the old tags, and
`packFamilyLLVM_preserves_old` preserves and reflects the old tagged relation,
PER membership, support and `Same` judgments.

The cross-language results are:

- `llvm_zig_agree`: `Agree zigPackModel llvmPackModel PackDomain
  Zigolean.Theory.Source.packNonzeroCore Zigolean.Lowering.Pack.emittedPack`.
- `pack_zig_llvm_same`: the corresponding `OpenCTT.Same` between `zigOpenModel`
  and `llvmOpenModel`.
- `pack_c_llvm_same_and_agree`: `OpenCTT.Same cOpenModel llvmOpenModel
  Sealean.C.Source.cPackProgram Zigolean.Lowering.Pack.emittedPack` and the
  operational `Agree` between `cPackModel` and `llvmPackModel`; the `Same` proof
  composes `pack_c_zig_same` with `pack_zig_llvm_same` through
  `OpenCTT.same_trans`.
- `packFamilyLLVM_llvm_mem_iff`: `PER.Mem (taggedPER packFamilyLLVM)
  ⟨Sum.inr 0, emittedPack⟩` holds and is equivalent to existence of a
  `RealisesOn` function on `PackDomain`.
- `pack_three_language_relation`: the C/Zig, Zig/LLVM and C/LLVM `Same`
  judgments together with the C/LLVM tagged relation under `packFamilyLLVM`.
- `emittedNoCopy` is a hand-built LeanLLVM `Function` with the same
  four-parameter shape that returns `.int 64 0` and writes no memory;
  `llvmNoCopy_realises` proves `llvmPackModel.Realises llvmNoCopySpec
  emittedNoCopy` on `PackDomain` under the same model and neutral decoder.
  `llvm_no_copy_tagged_and_distinct` places `emittedNoCopy` in the LLVM-tagged
  PER and proves it is not `Same` as `emittedPack`, not `Same` as C
  `cPackProgram`, not tagged-related to `emittedPack`, and differs from `packF`
  on `([7,0,9], [40,41,42,43])`. It is a control, not compiler output.

### LLVM negative controls

`SpecTransport/Tests/LLVMControls.lean` adds two concrete controls over the
actual adapter:

- `llvm_decoder_mutation_controls` accepts the canonical decode for
  `([7,0,9], [40,41,42,43])` and rejects a reversed destination prefix (same
  count and byte sum, different ordered bytes), a wrong count, a modified
  source window, a corrupted suffix, and a write outside the destination
  window.
- `llvm_ub_and_divergence_controls` exhibits an `unreachable` function reaching
  `.ub` in one step and a self-loop function with no finite return at any fuel;
  `llvmTotalSafe` and `llvmReturns` reject both, and the diverging function
  cannot realise `packSpec`.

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
  witness. That counterexample itself builds no LeanLLVM model; the native LLVM
  adapter is separate.

## Trust boundary and replay

- C text-to-term translation remains the trusted candidate command in SeaLean
  (`Sealean.C.Source.cPackProgram`); the C adapter cites
  `Sealean.C.Source.cPack_result`, `cPackPre`, and `cPackPost`.
- The Zig adapter concerns the fixed checked control term
  `Zigolean.Theory.Source.packNonzeroCore`; it does not certify fresh Zig output.
- The LLVM adapter is proved over the pinned LeanLLVM Nat-addressed model;
  `Pack/ZigToLLVM.lean` applies `pack_satisfies`
  (`Satisfies noCalls emittedPack liftedPackContract`) to the lowered
  `packNonzeroCore` term, whose identity is supplied upstream by `pack_lower`
  (`lower packNonzeroCore = .ok emittedPack`), to derive `llvmPack_realises`.
  Only ASTs are used (`emittedPack`, the `emittedNoCopy` realiser control, and
  the negative-control `emittedUb`/`emittedLoop`); no textual IR or Clang output
  is parsed, accepted or certified.
- Deferred gates: L3 strict C-to-LLVM validation of externally generated
  textual IR (including refusal or justified erasure of `nuw`/`nsw`,
  `inbounds`, attributes and metadata, and a Clang-produced candidate receipt);
  L4 an independent optimised LLVM implementation; L5 an executable client and
  resource/frame compatibility; L6 native execution and performance
  measurements; L7 heterogeneous dependent/resource formation. Two-route path
  agreement (`pack_paths_agree`, `pack_candidates_agree`), client reuse and
  compositionality remain deferred; `Pack/CToZig.lean` and `Pack/Diamond.lean`
  are docstring-only skeletons naming those obligations and claim nothing.
- `SpecTransport.Tests.Axioms` prints the assumption census for all C1–C69
  item declarations and cited SeaLean/Open CTT declarations; C52 is audit
  evidence with no theorem declaration. All rows use only `propext`,
  `Classical.choice`, and `Quot.sound` (or no axioms), with no `sorryAx`.

Replay on a Cloud worker from the repository root:

```bash
nix develop -c lake build SpecTransport
nix develop -c lake build SpecTransport.Core.Correspondence
nix develop -c bash tools/gen-lake-manifest.sh
```

The default build includes `Pack/LLVM.lean`, `Pack/ZigToLLVM.lean`,
`Pack/SameType.lean` and `Tests/LLVMControls.lean`, and its log carries the
`Tests/Axioms.lean` census. `SpecTransport.Core.Correspondence` imports only
`SpecTransport.Core.Interface`
and builds without Open CTT, SeaLean, Zigolean, or LeanLLVM. The Open CTT core
builds alone (`lake build` in its checkout, 9 jobs). Full replay requires the
pinned Open CTT source and the existing language pins; the manifest is generated
by `tools/gen-lake-manifest.sh`, never by `lake update`.
