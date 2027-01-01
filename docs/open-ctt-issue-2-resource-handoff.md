# Open CTT issue #2 phases II and IV: resource-aware server handoff

**Purpose:** handoff to the Open CTT research programme for `Server(I,O,P,Q)` and
the caller-owned cell experiment. This document is owned by `spec-transport`;
it changes no Open CTT files and makes no claim that the resource experiment is
already proved.

## Current integration pin and replay

- **C/Zig/LLVM integration commit:** `c52710c7d62ce8fb016f7edb6602b3bafebffafe`
  on `main` (`Add LLVM realiser and three-language same-type equality`), with
  Open CTT core pinned at `81a77b0b377c84e3799e0b4bde0689983f2b2d94`.
- Language pins remain SeaLean `cda04bf0f36f3baa78bd4dd81abe4176e46149ba`,
  Zigolean `0092d2110362f4f168e01266a33868613e96b864`, and LeanLLVM
  `dcfcb07491d200cde9179b59e044a0f49a3db722`.
- The existing interface, ownership split, theorem inventory, trust boundaries,
  and deferred gates are recorded in
  [`docs/open-ctt-integration.md`](open-ctt-integration.md).
- Replay from the repository root on a Cloud worker:
  `nix develop -c lake build SpecTransport` and
  `nix develop -c lake build SpecTransport.Core.Correspondence`. The first
  builds the C/Zig/LLVM correspondence and axiom census; the second is
  dependency-free except for `SpecTransport.Core.Interface`.
- The existing pack carrier is `PackBehaviour :=
  {p : PackInput // PackDomain p} → PackOutput`. `LanguageModel.decode` observes
  an initial state and final outcome, and the old `Agree`/`Same` results compare
  total endpoint functions; they do not express `P(r) → Q(r,o)` transfer,
  ownership return, sequential closure, or linking. Do not relabel this
  fixed-carrier result as `Server(I,O,P,Q)`: the resource development needs its
  own resource-aware carrier/boundary and must preserve the existing pack
  results separately (or prove an explicit inclusion/extension).
- Existing frame strengths are not interchangeable: C's `agreesOutside`
  constrains only `cell?` reads outside the destination footprint, while Zig
  preserves exact allocation records; LLVM is proved in the Nat-addressed
  LeanLLVM model, not a 64-bit ABI. Resource work must state the stronger frame,
  ownership, permissions, liveness, and address-placement assumptions it uses.

## Resource protocol and caller-owned cell obligations

### Protocol and boundary

For `Server(I,O,P,Q)`:

- A request `r : I` transfers the resource predicate/fragment `P(r)` to the
  server; a reply `o : O(r)` returns `Q(r,o)`; the successor must be ready for
  the next legal request.
- Define a boundary relation over the public state, private queue
  representation, and transferred resources. State exactly what the client may
  observe (replies, public resource/cell contents, and ownership/permissions),
  keeping private queue layout and scratch state hidden.
- For the caller-owned cell pop, the client lends exclusive write access to one
  cell and retains a disjoint frame. On success the cell contains the removed
  value; on empty it is returned unchanged. In both cases the client can read
  and reuse the cell and issue another request.

### One-request rule and closure

For every accepted candidate and every boundary-related concrete state and
legal request `r`, with **every** permitted disjoint caller frame:

1. **Safe progress and definedness.** The request has a safe, defined execution
   and reaches one reply `o : O(r)` and successor state; fault, UB, stuckness,
   and divergence are excluded. The obligation quantifies over all admitted
   requests, not one successful trace.
2. **Ownership transfer and return.** `P(r)` is consumed and `Q(r,o)` is
   returned exactly once. For a cell request, exclusive write access and the
   cell are returned exactly once to the caller; no alias, duplicated ownership,
   retained permission, or hidden allocation remains. Liveness and allocator
   metadata needed by the caller are preserved.
3. **Frame preservation.** Every permitted cell, byte, allocation, and
   permission outside the owned footprint and inside the caller frame is
   preserved with its required contents and metadata. Correct public replies are
   insufficient if a framed cell is corrupted or ownership is retained.
4. **Public correspondence.** The reply matches the `Server` protocol; a
   successful pop places the removed value in the cell, while an empty reply
   leaves it unchanged. The abstract queue state and returned resource match
   `Q(r,o)`.
5. **Successor closure.** The post-state satisfies the boundary relation and is
   ready for every next legal request, including a second request after both
   success and empty replies. The successor relation must be closed, not merely
   true for the first request.
6. **Candidate validation.** Bind any candidate to its exact source/IR/object
   bytes, producer, command, target/data layout, versions, parse/validation
   result, theorem, and assumptions. A successful validator proves the candidate
   realises the same resource-aware behaviour as the source anchor (or satisfies
   the resource-aware specification on its admitted domain); without a source
   anchor only common-realiser existence is available, not a named source
   function. Mutating or replacing the artefact invalidates the receipt;
   unsupported constructs are rejected. A hand-written control is not labelled
   compiler output.

### Client, replacement, and rejection controls

- Verify a client that branches on the first reply, reads and reuses the
  returned caller-owned cell, and issues another request. Its public
  specification and proof must be frozen before introducing a third
  representation.
- A third representation needs one local realisation proof. Replacement must
  follow from the generic `Same`/linking result at the resource-aware interface,
  without editing the client proof or proving a new pairwise simulation.
- Boundary adapters and wrappers must prove the concrete entry, ABI, ownership,
  and frame translation needed for linking; linked executions must be safe,
  preserve the caller frame, and satisfy progress and the stated result. Raw
  binary substitution is not claimed from functional equality.
- Reject, naming the failed obligation: (a) a server returning the right replies
  while corrupting a framed cell; (b) a server returning the right replies while
  silently retaining ownership of the cell or `Q(r,o)`; and (c) a server that
  diverges on a later request. Exercise these on concrete candidates where
  possible, alongside the existing LLVM mutation, UB, and divergence controls.

## Ownership split

| Owner | Owns |
| --- | --- |
| **Open CTT (generic)** | The resource-aware `Server(I,O,P,Q)` protocol, `P/Q` transfer and boundary/public-observation interface, caller-owned cell protocol, one-request and successor-closure theorem schema, frozen-client and substitution-under-linking results, generic resource-sensitive composition/sequential closure needed for client reuse, support/factorisation/conservative extension at the resource-aware carrier, generic rejection counterexamples, and the abstract third-representation replacement theorem. Must remain independent of concrete language semantics and must not import `spec-transport`, SeaLean, Zigolean, or LeanLLVM. |
| **spec-transport** | Cross-language resource-aware adapters and instantiations for C/Zig/LLVM; concrete boundary `P/Q`, ownership, frame, and observation mappings; per-candidate local realisation and validation receipts; cross-language `Same`, conservative extension, and client-linking/wrapper theorems at concrete interfaces; concrete third-representation replacement and rejection tests; keeping the existing C/Zig/LLVM pack correspondence replayable without duplicating generic `Same` or the generic server protocol. |
| **SeaLean** | C syntax, parsing and translation trust boundary, memory/layout model, checked cell/array assertions, permissions, liveness and frame preservation, and the C implementation's one-request/cell proofs (plus any C wrapper/entry binding). Reusable C facts stay beside the C semantics. |
| **Zigolean** | Zig execution semantics, slices/allocations and representation invariants, ownership/frame preservation, candidate and third-representation local realisation proofs, and the lowering relationship and preservation theorem for any Zig-to-LLVM route. Reusable Zig facts stay beside the Zig semantics. |
| **lean-llvm** | LLVM syntax, memory, pointer/allocator/call semantics, strict textual-IR/Clang validation with refusal or justified erasure of unsupported flags/attributes/metadata, total safety (excluding UB/fault/stuck/divergence), load-bearing frame/ownership/replacement lemmas, and lowering/adequacy bridges to the resource-aware boundary. Any ABI or address-space restriction must be explicit in the shared domain. |

`imperative-ctt` supplies the operational resource-sensitive language and
procedure/composition theory used by phase I, and `metamorph-ctt` owns candidate
representation transformations and certificates; neither is folded into the
Open CTT generic column, SeaLean, Zigolean, or LeanLLVM rows above.
