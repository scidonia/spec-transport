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
| [scidonia/Sealean](https://github.com/scidonia/Sealean) | `cda04bf0f36f3baa78bd4dd81abe4176e46149ba` (branch `pack-nonzero-kernel`) | C syntax, parsing, execution, memory, contracts, source-pinned `pack_nonzero` kernel |
| [scidonia/zigolean](https://github.com/scidonia/zigolean) | `0092d2110362f4f168e01266a33868613e96b864` | Zig syntax, slices, contracts and lowering |
| [scidonia/lean-llvm](https://github.com/scidonia/lean-llvm) | `dcfcb07491d200cde9179b59e044a0f49a3db722` | LLVM parsing, memory-aware execution and refinement |
| [scidonia/open-ctt](https://github.com/scidonia/open-ctt) | `81a77b0b377c84e3799e0b4bde0689983f2b2d94` | Generic CTT theory: realisation, `Same`, support, tagged PER, factorisation and finite counterexamples |
| `leanprover-community/mathlib4` | `56a005855ea17e0b0958f73ec801ae140b0a1679` | LeanLLVM dependency |

The three language repositories and Open CTT pin Lean `4.35.0`. Open CTT has no
package dependencies (empty `lake-manifest.json`) and is imported one way: only
`SpecTransport.Core.OpenCTTBridge` and `SpecTransport.Pack.OpenCTT` import it,
and its core imports no SpecTransport, SeaLean, Zigolean or LeanLLVM module.
`lakefile.toml` and `lake-manifest.json` resolve exactly one copy of LeanLLVM,
at Zigolean's inspected pin `dcfcb07`. `flake.nix` supplies the Lean toolchain,
mathlib and LeanLLVM's transitive Lean requires from the locked nixpkgs
`leanPackages` set, plus the pinned SeaLean, Zigolean and Open CTT sources;
every package is materialised into a writable user cache so Lake can build
outside the Nix store. `lake update` and `lake upgrade` are refused by the
shell's `lake` wrapper; change a pin in `flake.nix`, `lakefile.toml` and
`tools/gen-lake-manifest.sh` together and regenerate the manifest with
`tools/gen-lake-manifest.sh`.

## Build and replay

All Lean builds run on a Cloud worker, never on the development host. From the
repository root on a worker:

```bash
nix develop -c lake build
```

The default target is `SpecTransport`, which imports `SpecTransport.Smoke` —
the dependency smoke module importing `Sealean.External`,
`Zigolean.Theory.Source.Contracts.PackNonzero`, `Zigolean.Lowering.Pack.Loop`,
`Zigolean.Lowering.Pack.Compose` and `LeanLLVM.Refinement.Relation` — together
with the shared interface, the generic correspondence theorems
(`SpecTransport/Core/Correspondence.lean`), the Open CTT bridge
(`SpecTransport/Core/OpenCTTBridge.lean`), the `packNonzero` contract, the
SeaLean C kernel adapter (importing `Sealean.C.Source.PackNonzero`), the Zig
control adapter, the C/Zig Open CTT instances
(`SpecTransport/Pack/OpenCTT.lean`), the docstring-only `Pack/CToZig.lean` and
`Pack/Diamond.lean` skeletons, the negative controls
(`SpecTransport/Tests/Negative.lean`, `SpecTransport/Tests/Counterexamples.lean`)
and `SpecTransport/Tests/Axioms.lean`, whose `#print axioms` rows appear in the
build log and must name only `propext`, `Classical.choice` and `Quot.sound`, or
no axioms, with no `sorryAx`.

`SpecTransport.Core.Correspondence` imports only
`SpecTransport.Core.Interface` and builds without Open CTT, SeaLean, Zigolean
or LeanLLVM:

```bash
nix develop -c lake build SpecTransport.Core.Correspondence
```

Regenerate the committed manifest inside the dev shell when a dependency pin
changes:

```bash
nix develop -c bash tools/gen-lake-manifest.sh
```

The manifest generator is deterministic, needs no network, and reads
`SPEC_TRANSPORT_LEANLLVM_SRC`, which the dev shell sets to the cleaned LeanLLVM
pin source; it prepends the pinned LeanLLVM, SeaLean, Zigolean and Open CTT
entries ahead of LeanLLVM's own packages.

## Correspondence and the Open CTT bridge

`SpecTransport/Core/Correspondence.lean` defines the generic cross-language
vocabulary over `LanguageModel`: `ReturnsOfTotal` (every safe start has a
returning outcome), `RealisesOn` (realisation on the admitted subtype
`{x // D x}`) and `Agree`, the cross-run relation over represented starts and
returning outcomes. `Agree` is defined independently of any common realiser and
is definitionally `Validated` at the specification domain
(`agree_iff_validated`). The generic results are:

- With coverage on both sides and `ReturnsOfTotal` on both sides,
  `agree_iff_exists_unique_common_realises`: `Agree L₁ L₂ D m₁ m₂` holds iff
  there is a function realised by both `m₁` on `L₁` and `m₂` on `L₂`, and every
  such common function is equal to it.
- The source-anchored rule `realisesOn_agree_iff`: given `RealisesOn L₁ D m₁ f`
  together with coverage and return totality on the source side only,
  `Agree L₁ L₂ D m₁ m₂ ↔ RealisesOn L₂ D m₂ f`.
- `agree_symm` gives symmetry of `Agree`.

`SpecTransport/Core/OpenCTTBridge.lean` connects that interface to the pinned
Open CTT theory. The carrier at an admitted domain is
`Behaviour X Y D := {x : X // D x} → Y`; `openModelOf` turns a language model
with coverage and `ReturnsOfTotal` into an `OpenCTT.Model (Behaviour X Y D)`
with `Prog := M`, `realises := RealisesOn` and uniqueness from
`realisesOn_unique`. `openCTT_same_iff_agree` and `openCTT_same_iff_validated`
identify `OpenCTT.Same` with `Agree` and `Validated`, `agree_trans` establishes
transitivity of `Agree` by instantiating `OpenCTT.same_trans` through
`openCTT_same_iff_agree`, and `openCTT_supports_iff`
identifies `OpenCTT.Supports` with existence of a realising program.

`SpecTransport/Pack/OpenCTT.lean` instantiates the interface on `PackDomain`:
`cOpenModel` and `zigOpenModel` are `OpenCTT.Model PackBehaviour` instances;
`pack_c_zig_agree` and `pack_c_zig_same` record agreement of
`Sealean.C.Source.cPackProgram` and `Zigolean.Theory.Source.packNonzeroCore`,
`pack_taggedPER_c_mem_iff` identifies C membership in the Open CTT tagged PER
for the two-model family with existence of a realised function, and
`zig_realises_of_c_agree` recovers `zigPackModel.Realises packSpec q` from the
C certificate plus `Agree` against `q`.

### Neutral observations and frames

`SpecTransport/Pack/C.lean` and `SpecTransport/Pack/Zig.lean` decode the common
observation `(k, x', d')` with `cPackNeutralDecode` and `zigNeutralDecode` from
the actual return value and final buffers, using the caller's block or slice
identities, offsets and extents, the count-width bound `k < 2^64`, the
readability or initialisation condition, and the permitted frame. Neither
decoder nor its uniqueness proof mentions `retained`, `countNZ`, `nthNZ` or
`packF`; those equations occur only in the equivalence and realisation proofs
(`cPackNeutralDecode_iff_pack`, `zigNeutralDecode_iff_pack`,
`cPack_neutral_observation_eq_packF`, `zig_neutral_observation_eq_packF`). The
old pack-specific relations are preserved as `cPackPackDecode` and
`zigPackDecode`, identified with the neutral relation plus `y = packF p` on
represented starts; `cPack_covers`, `zigPack_covers`, `cPack_realises` and
`zig_control_realises` keep their statements on `PackDomain`, including the
empty buffer.

The C and Zig frame strengths differ and are not claimed equal:

- C's `Sealean.Contracts.agreesOutside` equates only `cell?` reads outside the
  destination footprint `Footprint.range db doff cap`; it does not constrain
  other blocks' metadata, writability or `Mem.next`. Source preservation and
  the final buffer values are established by `cPackPost`
  (`cPack_neutral_observation_eq_packF`).
- Zig's frame is exact `Heap.lookup` equality for every allocation other than
  the source and destination, recording the whole `Alloc` record.
- C's `Offset` is `Nat` and may be zero; `cPackPre` enforces distinct nonzero
  block ids, and `cPackNeutralDecode` carries the caller's source and
  destination offsets as witness data rather than fixing them to zero.

Initial source and destination bytes are pinned by representation
(`cPackRepresent` and `zigRepresent`), and the algorithm's count and
retained-prefix equations are proved in realisation, not built into the
decoders.

### Negative controls

`SpecTransport/Tests/Counterexamples.lean` carries second behaviours and failed
obligations, and `SpecTransport/Tests/Negative.lean` adds
`reversed_prefix_observation_counterexample`, which separates the ordered
observation from count and byte-sum equality.

- `noCopyModel` and `noCopySpec` define a second behaviour `(0, x, d)` over the
  same neutral observation format; `no_copy_second_behaviour` and
  `zero_no_copy_counterexample` show neutral agreement while `packF` fails on
  the nonzero input `([7, 0, 9], [40, 41, 42, 43])`.
- `missing_middle_state_vacuity` uses the legal empty buffer `([], [])` and an
  unrepresented middle model to show cross-run agreement becomes vacuous
  without coverage.
- `safety_without_returns_uniqueness_failure` shows a model with safety but no
  returning outcome admits distinct `RealisesOn` functions.
- `domain_restricted_equality_failure` separates agreement on an admitted
  subtype from unrestricted function equality.
- `openCTT_shared_behaviour_absent_in_zig` reuses Open CTT's `KeepClear` models:
  C and LLVM share `clear` while no Zig model shares it; completed triangles
  still commute, but the endpoint equality has no Zig witness. It builds no
  native LeanLLVM model.

The integration record, including the agreed interface, Open CTT ownership and
remaining assumptions, is
[`docs/open-ctt-integration.md`](docs/open-ctt-integration.md).

## Trust boundary inventory

The dependency re-validation recorded so far; each line names what is trusted
by the existing sibling proof and where the boundary is:

- **SeaLean C source kernel.** The native C fact lives beside the semantics in
  SeaLean branch `pack-nonzero-kernel`, commit `cda04bf`: `c/pack_nonzero.c` is
  read through `candidateProgram` to emit `Sealean.C.Source.cPackProgram`; the
  kernel checks that term's verdict and typing (`cPackProgram_check`,
  `cPackProgram_typed`), and `Sealean/C/Source/PackNonzero.lean` proves
  `cPack_satisfies` and `cPack_result` over the independent source semantics.
  `Sealean/C/Source/Rules.lean` carries the reusable source statement/loop
  rules and the relocated source helpers. The parser, translator,
  `emitProgramExpr` and `checkProgram_sound` are trusted front-end machinery;
  the text-to-term binding is not a compiler proof. `SpecTransport/Pack/C.lean`
  is adapter-only and cites the upstream kernel rather than re-proving it.
- **Zigolean control kernel.** `packNonzeroCore` is a literal elaborated core
  term with spans; `packNonzero_triple` and `packNonzero_satisfied` prove the
  term, so a changed body needs its own evidence. Zigolean's lowering of that
  exact term is proved by `pack_lower` and `pack_lower_satisfies`. The relation
  of `examples/zig/kernels/packNonzero.zig` to that term is Zigolean's trusted
  surface parser/elaborator boundary checked by existing tests, not a kernel
  theorem; no generated Zig candidate is claimed in this slice.
- **Open CTT core.** Pinned at `81a77b0b`, Open CTT owns abstract realisation
  with single-valuedness, `Same`, symmetry, transitivity, the tagged PER,
  support, exact intermediate-language factorisation and the finite
  counterexamples such as `KeepClear`. Its core has no package
  dependencies and imports no SpecTransport, SeaLean, Zigolean or LeanLLVM
  module. `SpecTransport.Core.OpenCTTBridge` and
  `SpecTransport.Pack.OpenCTT` are the only generic modules importing Open CTT
  (`OpenCTT.Core.Realisation`, `OpenCTT.Core.Support`); no second `Same` is
  defined in SpecTransport. SpecTransport owns the operational definitions,
  `Covers`, `ReturnsOfTotal`, the neutral C/Zig decoders, both correspondence
  directions, the native C/Zig instances, the concrete negative tests and
  future LLVM integration.
- **Neutral observation decoders.** `cPackNeutralDecode` and
  `zigNeutralDecode` observe `(k, x', d')` from the actual return value and
  final buffers, using caller block or slice identities, offsets and extents,
  `k < 2^64`, readability or initialisation checks and the permitted frame;
  the pack-specific relations survive as `cPackPackDecode` and
  `zigPackDecode`, identified with the neutral relation plus `y = packF p` on
  represented starts. The C frame `agreesOutside` equates only `cell?` reads
  outside the destination footprint and leaves other blocks' metadata,
  writability and `Mem.next` unconstrained; the Zig frame is exact
  `Heap.lookup` equality for allocations other than the source and destination;
  the two strengths are not claimed equal. C's `Offset` is `Nat` and may be
  zero; `cPackPre` enforces distinct nonzero block ids.
- **LeanLLVM parser and scope.** LeanLLVM is pinned at `dcfcb07` and compiled by
  `SpecTransport.Smoke` together with the existing Zigolean lowering proof; no
  LLVM candidate is accepted and no LLVM theorem is claimed in this slice. The
  inspected `LeanLLVM.Parser` accepts and drops `add`/`sub`/`mul`/`shl`
  `nuw`/`nsw` flags, `inbounds` and `!tbaa` attachments, and some function and
  return attributes; a future proof over imported IR carries a superset of the
  source text's defined inputs until strict validation is added.
- **Deferred obligations.** The generated Zig candidate and text-to-term
  binding, native LLVM model integration, two-route path agreement
  (`pack_paths_agree`, `pack_candidates_agree`) and client reuse across
  accepted candidates, strict Clang-produced C→LLVM validation, compositionality
  across implementations and the change experiments remain outside this result.
  `Pack/CToZig.lean` and `Pack/Diamond.lean` are docstring-only skeletons naming
  the reserved obligations and claim nothing.
- **No external calls, no compiler-correctness claim.** The contracts are over
  the native models' executions. Clang, Zig compilers, the linker and machine
  code remain outside this result; a future accepted candidate needs an explicit
  artefact-to-term binding and a receipt.

## License

Apache License 2.0. See [`LICENSE`](LICENSE).
