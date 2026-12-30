# A graph of verified specification translations

**Implementation handoff · Scidonia · 30 December 2026**

**Recommended home** — a new Lean repository, `scidonia/spec-transport`. Start with SeaLean → Zigolean and SeaLean → lean-llvm. Reuse Zigolean’s existing lowering to close the first triangle.

**Question.** Suppose we have proved a C procedure correct. Can we take the type with us to Zig or LLVM, let an untrusted program propose the implementation, and decide whether to accept that particular artefact by checking a proof?

We want to be free to write a different algorithm, use a different memory representation, or ask a compiler for its best effort. We also want to know precisely what remained true. The output of this experiment is a checked judgement about the actual candidate, with a record of the assumptions under which the judgement holds.

## 1. The first demonstration

Use a byte-compaction procedure. It writes the nonzero bytes of an input into an output buffer in order, returns the number written, preserves the unwritten suffix, and leaves the input and unrelated memory alone.

```mermaid
flowchart TD
    C["SeaLean · C body"] -->|"Generate Zig and check it"| Z["Zigolean · packNonzero"]
    C -->|"Validate Clang output"| D["lean-llvm · direct candidate"]
    Z -->|"Reuse the proved lowering"| V["lean-llvm · emittedPack"]
    D -->|"Decode public observations"| O["Count, ordered bytes, suffix and frame"]
    V -->|"Decode public observations"| O
```

The direct and indirect LLVM procedures can have completely different control flow. Given the same legal abstract input, both must produce the specified public observation. A downstream client should consume either proof without learning which route produced the implementation.

Three distinct results are worth reporting.

1. **C → Zig.** A generated Zig source file is checked against the transported C specification. This is a useful result even without LLVM.
2. **C → LLVM.** A particular Clang output is checked against the same source specification without assuming Clang correct.
3. **Path coherence.** We prove that direct transport and transport via Zig agree on a declared common domain. Then we use that law on two actual LLVM artefacts.

A proof for an existing hand-written Zig kernel is an excellent positive control. A transpilation claim additionally requires running a producer on the C input and checking what it actually emitted.

## 2. Repository boundaries and permission to change them

The project owner explicitly authorises changes across the participating repositories to establish coherence laws. Put each reusable fact beside the semantics that makes it true. Keep cross-language obligations and artefact receipts in the new repository. Changes to the native semantics or public contracts require a documented reason and regression tests. Never weaken a contract just to make a route commute.

| Repository and inspected revision | Owns | First contribution |
|---|---|---|
| [scidonia/sealean · 68cae87](https://github.com/scidonia/sealean/tree/68cae87f3ee5b70c1496496353f733e78c56fa70) | C syntax, parsing, execution, memory, contracts | A source-pinned C kernel, total correctness and lemmas exposing its return, footprint and frame through the existing public interface. |
| [scidonia/zigolean · 0092d21](https://github.com/scidonia/zigolean/tree/0092d2110362f4f168e01266a33868613e96b864) | Zig syntax, slices, allocations, contracts and existing lowering | Bind the accepted Zig text to the proved term. Export its logical byte view, placement facts and an input-indexed LLVM postcondition. |
| [scidonia/lean-llvm · dcfcb07](https://github.com/scidonia/lean-llvm/tree/dcfcb07491d200cde9179b59e044a0f49a3db722) | LLVM parsing, memory-aware execution, contracts and refinement | A strict validation entry point for actual IR, plus any missing memory, definedness and postcondition lemmas. |
| [scidonia/imperative-ctt · 1c8a899](https://github.com/scidonia/imperative-ctt/tree/1c8a8999af5b8914c389d64ee2dfa59ddf3f9e1a) | The resource-sensitive PER theory, realisation and factorisation | Supply generic mathematical lemmas if useful. Keep the existing semantics independent of the three language backends. |
| **scidonia/spec-transport** | Language-independent interfaces, adapters, graph laws, experiments | Prove the cross-language theorems, run candidate producers, pin exact inputs and report accepted and rejected outputs. |

Leave [scidonia/transport](https://github.com/scidonia/transport/tree/1771fda451c6faac8d05572f60cdba606b5c493d) focused on type-preserving supercompilation for Martin-Löf type theory. The present project needs independent operational languages and heterogeneous memories. It can reuse ideas without entangling the builds.

### Resolve the package graph first

The three language repositories inspected pin Lean 4.35.0. [Zigolean’s Lake file](https://github.com/scidonia/zigolean/blob/0092d2110362f4f168e01266a33868613e96b864/lakefile.toml) already requires `LeanLLVM` at `dcfcb07491d200cde9179b59e044a0f49a3db722`. The inspected lean-llvm main was [177 commits ahead](https://github.com/scidonia/lean-llvm/compare/dcfcb07491d200cde9179b59e044a0f49a3db722...cb362a32a7b4fe73e8d2add3cf358a1c8cafec71). Start at Zigolean’s pin to reproduce the existing lowering. Resolve exactly one copy of LeanLLVM in the shared build.

- Build a smoke module importing `Sealean.External`, `Zigolean.Theory.Source.Contracts.PackNonzero`, `Zigolean.Lowering.Pack.Loop`, `Zigolean.Lowering.Pack.Compose` and `LeanLLVM.Refinement.Relation`. Import the actual submodules. The Zigolean root is minimal.
- If a newer lean-llvm is required, port Zigolean on a compatibility branch, update all Lake and Nix pins together and rerun its source and lowering proofs. Follow [Zigolean’s manifest instructions](https://github.com/scidonia/zigolean/blob/0092d2110362f4f168e01266a33868613e96b864/AGENTS.md). Use its generator rather than running `lake update` there.
- The combined proof should depend on public projections of the native models. Keep SeaLean free of Zigolean imports, and keep both language libraries free of imports from the new comparison repository. If common definitions eventually need to move upstream, extract a small dependency-free package after two real instances demonstrate the need.
- Use the repository-specific build and trust rules in each checkout. Record the resolved SHAs, clean build commands and proof footprints. Keep experiments independent of ongoing SeaLean views and Imperative CTT dependent-substitution work.

Suggested files in the new package, with each row denoting Lean modules under `SpecTransport/`.

| Modules | Responsibility |
|---|---|
| `Core/Interface`, `Core/Edge`, `Core/Path` | Admitted states, observations, realisation, identity, composition, domain restrictions and proof of agreement. |
| `Adapters/SeaLean`, `Adapters/Zigolean`, `Adapters/LeanLLVM` | Projection and adequacy theorems for native executions. |
| `Pack/Spec`, `Pack/C`, `Pack/Zig`, `Pack/LLVM` | One mathematical contract, three interpretation proofs. |
| `Pack/CToZig`, `Pack/CToLLVM`, `Pack/ZigToLLVM`, `Pack/Diamond` | Actual translation witnesses, agreement of translated specifications and client reuse. |
| `Tests/Negative`, `Tests/Axioms` | Counterexamples, mutation controls and dependency audit. |

Keep source fixtures, generated text, manifests and proof declarations together under version control. The graph of translations can have cycles. The Lake dependency graph must remain acyclic.

## 3. What exactly does the checker accept?

In CTT, $n=n:A$ is a membership judgement. From membership of $n$ and membership of an arbitrary target $m$ in the translated procedure type, we cannot in general conclude that $m$ computes what $n$ computes. Increment and reset may both inhabit a counter-to-counter type.

Distinguish two modes. Name the mode in every result.

- **Specification-directed replacement.** Both programs satisfy the same public contract. Any behaviour that contract leaves open may differ. The claim is substitutability for clients proved against that contract.
- **Behaviour-directed validation.** Fix the actual abstract function $f$ realised by the source at the chosen observation. Require the candidate to realise its transport. This is stronger whenever the initial contract underspecifies the effect.

For the first experiment use a deterministic, total contract on public observations. Let $X$ describe legal abstract inputs and $Y$ describe public outcomes. For each language $i$, give an input representation relation $R_i(x,s)$ and an output relation $O_i(x,s,y,o)$, where $s$ is the initial concrete state and $o$ the concrete outcome. Including the initial state lets us express frames. Write

$$
m\Vdash_i f \quad\Longleftrightarrow\quad
\forall x\in X,\ \forall s.\ R_i(x,s)\Rightarrow
\mathrm{TotalSafe}_i(m,s)\ \land
\forall o.\ \mathrm{Returns}_i(m,s,o)\Rightarrow O_i(x,s,f(x),o).
$$

Require an actual normal return, no faults or undefined behaviour, no divergent maximal run and preservation of the specified frame. Prove coverage of the admitted inputs and uniqueness of the decoded public observation on represented runs. Record what happens on rejected or unrepresentable inputs. A validator must never silently discard one.

Keep the common function through type formation. For a procedure interface $A_i$, write $A_i[f]=\{m\in A_i\mid m\Vdash_i f\}$. This is the type whose membership is checked on the other side. The [factorisation theorem](https://github.com/scidonia/imperative-ctt/blob/1c8a8999af5b8914c389d64ee2dfa59ddf3f9e1a/ImperativeCTT/Comparison/Factorisation.lean) motivates this formulation. It is proved for its own model. Establish the corresponding adapter laws before using it for C, Zig or LLVM. An existential proof by choice does not provide an executable specification extractor.

An edge $e:i\to j$ supplies a specification translation $T_e$, a domain and a proof that it preserves the chosen observations. A candidate producer is a separate, untrusted operation. Given exact artefact-to-term bindings, the acceptance rule is

$$
\frac{n\Vdash_i f\qquad \mathrm{SoundTransport}(e,f)\qquad m\Vdash_j T_e(f)}
     {\mathrm{Validated}_e(n,m,f)}.
$$

Define the conclusion independently as a cross-run statement. For every admitted related pair of starts, both executions are safe and total, both return the same abstract result after decoding, each preserves its frame, and the final public states remain related. Prove this conclusion from the premises. Defining it as the conjunction of the premises would hide the most interesting obligation.

For the first instances, share $X,Y,f$. Transport changes how we represent and prove the contract in each language. We need no universal compiler theorem, no proof that an oracle always succeeds and no global bijection between heaps.

### Recover the original CTT judgement

For total procedures that respect input equality, define $a=b:A_i$ by equality of the public functions they realise on $D$, including the heap effect. Prove that this is a PER using coverage and uniqueness. If the language already supplies a procedure PER, prove the connection to it or qualify the result as equality in this particular observation model.

$$
\frac{a=b:A_i \qquad \mathrm{Validated}_e(a,a',f)\qquad \mathrm{Validated}_e(b,b',f)}
{a'=b':T_e(A_i)}
$$

Prove this rule for the chosen PER and iterate it along a path. In the case $a=b=n$, an oracle may return two different candidates. Once both have been checked against the same transported function, we should obtain $m_1=m_2:[A]$. That is the useful reading of $[n]$ when compilation is allowed to be a search. A weaker contract permits the analogous rule only for observations it determines.

## 4. The laws that make this a graph

| Law | Required theorem |
|---|---|
| Coverage | Each advertised abstract input can be represented. For each admitted source call the target precondition is reachable under the stated marshalling relation. Every legal target representative is covered by the proof. |
| Identity | Transport along the empty path preserves the admitted domain and the observable contract. |
| Composition | If the first edge produces the assumptions needed by the second, the composed edge is sound. Otherwise expose the residual restriction. Prove composition of the actual input and output relations. |
| Path agreement | On a named common domain, two paths transport the source contract to equivalent public obligations. Prove both directions after decoding. If only implication holds, record directed refinement. |
| Equality and client reuse | Implementations of the same transported function agree at the target observation. Prove a client theorem once and instantiate it on each implementation. |
| Sequential reuse | Relate final states strongly enough to start the next call. Test this by passing the result to a consumer that reads the modified heap. |

For a C contract $S$, the first nontrivial path law is

$$
T_{C\to LLVM}(S)\ \simeq_D
T_{Zig\to LLVM}(T_{C\to Zig}(S)).
$$

Compare preconditions and allowed public outcomes for arbitrary represented starts. Agreement of two successful executions alone is weaker. Conversely, path agreement alone proves nothing about an unchecked artefact. Keep separate theorems for the specification law and the implementations.

The diagram uses Zig slices on one route and C pointers on the other. The final LLVM functions may take different argument lists. Use explicit entry maps and result decoders. Do not equate argument lists, fuel budgets, register names or complete heaps. If claiming drop-in binary replacement, add and verify the ABI adapter separately.

## 5. The common type for `packNonzero`

Let $x$ be the initial source bytes and $d$ the initial destination bytes. Write $n=|x|$, $c=|d|$. Define

$$
u=\operatorname{filter}(\lambda b.\ b\ne 0,x),\qquad k=|u|,\qquad
F(x,d)=(k,x,u\mathbin{+\!+}\operatorname{drop}(k,d)).
$$

The result consists of the return value, final source and complete final destination. Require a separate frame theorem for all other caller-owned state. A procedure may use private scratch space if the representation relation hides it and the resource contract permits it.

Use a 64-bit target and two distinct live allocations with non-overlapping extents. Require readable initialised input, a writable destination with all bytes initially defined, and $0\le n\le c<2^{64}$ with $n\le 2^{63}$. The final bound comes from Zigolean’s current LLVM proof. Include validity of all addressed bytes and any stricter layout or object-size bounds required by the models. **Define $D$ explicitly before proving coverage.** Length inequalities by themselves do not guarantee that two allocations fit. Provide constructive placement witnesses. Give empty buffers a valid representation in each model, using a backing cell outside the logical range if necessary. If a model cannot represent an empty slice that way, publish that restriction and a separate empty-case obligation.

For $x=[7,0,9]$ and $d=[40,41,42,43]$, the result is $(2,[7,0,9],[7,9,42,43])$. Reversing the prefix yields the same count and the same checksum of 16. This is why the equality proof must compare the ordered bytes even though our first downstream client merely adds them.

### Prove the C anchor in SeaLean

Proposed input for the admitted C fragment, subject to a parser smoke test. Use the actual preprocessed declarations and layout agreed with SeaLean.

```c
uint64_t pack_nonzero(uint8_t *src, uint64_t n, uint8_t *dst, uint64_t cap) {
    uint64_t i = 0;
    uint64_t k = 0;
    while (i < n) {
        uint8_t b = src[i];
        if (b != 0) {
            dst[k] = b;
            k = k + 1;
        }
        i = i + 1;
    }
    return k;
}
```

The caller establishes $n\le\mathtt{cap}$. Source immutability is a proof obligation. Keep the signature explicit even though the body never inspects the capacity.

1. Use [`importCandidate`](https://github.com/scidonia/sealean/blob/68cae87f3ee5b70c1496496353f733e78c56fa70/Sealean/C/Source/Candidate.lean) with the expected signature, entry and layout. Pin the preprocessed bytes. Feed the same translation unit to Clang. Check widths and signedness in both front ends.
2. At loop head, $i\le n$ and $k$ equals the length of the filtered first $i$ bytes. The destination contains precisely that prefix followed by the old suffix from $k$. Preserve the source and frame. On the store branch $k\le i<n\le c$. Use $n-i$ for termination and discharge promotions, arithmetic and pointer validity in the native model.
3. Prove [`SequentialContract.Satisfies`](https://github.com/scidonia/sealean/blob/68cae87f3ee5b70c1496496353f733e78c56fa70/Sealean/External/Compose.lean) with no admitted faults or opaque external assumptions. Retain the heap postcondition alongside `SequentialContract.toSingleThreadTheorem`. Export a data-dependent frame lemma if the generic footprint is too coarse. Prove `c_pack_realises` for $F$.

### Check the Zig output

Use [the existing Zig kernel](https://github.com/scidonia/zigolean/blob/0092d2110362f4f168e01266a33868613e96b864/examples/zig/kernels/packNonzero.zig) as a control. Its interface is

```zig
pub fn packNonzero(src: []const u8, dst: []u8) usize
```

Map each pointer and its length to a slice starting at offset zero in a separate allocation. Prove the slice entry conditions, the return conversion and the mapping of updates back to the caller. This is a semantic calling convention. A callable C wrapper would be a further artefact to verify.

- Relate [`countNZ`, `nthNZ` and `PackPost`](https://github.com/scidonia/zigolean/blob/0092d2110362f4f168e01266a33868613e96b864/Zigolean/Theory/Source/PackNonzero.lean) to the list definition of $F$. Reuse [`packNonzero_triple` and `packNonzero_satisfied`](https://github.com/scidonia/zigolean/blob/0092d2110362f4f168e01266a33868613e96b864/Zigolean/Theory/Source/Contracts/PackNonzero.lean). Supply the frame condition excluding the destination. Bridge the finite execution in `SourceTotalCorrect` to the required all-runs statement by proving or reusing determinism and terminality.
- Run a small AST emitter or an LLM on the admitted C input. Freeze the contract first. Keep generated Zig text, parse and elaborate it, then prove the resulting term realises $F$. If it matches `packNonzeroCore`, exhibit that equality, accounting for spans. If it differs, prove the new body directly or justify a semantics-preserving transformation. Demonstrate one structural variation, such as a different branch arrangement.
- Record where text-to-term correspondence is proved and where a front end is trusted. A proof about a literal Lean term alone gets a model-only label. Changing a generated store must invalidate the binding or the proof.

## 6. Close the triangle at LLVM

### Via Zig

Start with [`Placement` and `Placed`](https://github.com/scidonia/zigolean/blob/0092d2110362f4f168e01266a33868613e96b864/Zigolean/Lowering/Rel/Placement.lean). They relate allocation identities to separated addresses and preserve byte values and initialisation. [`pack_lower`](https://github.com/scidonia/zigolean/blob/0092d2110362f4f168e01266a33868613e96b864/Zigolean/Lowering/Pack/Equality.lean) identifies the emitted function. [`pack_lower_satisfies`](https://github.com/scidonia/zigolean/blob/0092d2110362f4f168e01266a33868613e96b864/Zigolean/Lowering/Pack/Loop.lean) supplies its memory-aware contract. This theorem concerns Zigolean’s lowering of that exact core term. A changed Zig body needs its own lowering evidence. Stock Zig compiler output would be another candidate.

The important gap to check is the identity of the input. `PackFinished` existentially quantifies a placement, byte functions and allocation IDs. Prove that any such witnesses for the same arguments and initial memory give the same visible bytes, lengths and result. Alternatively, expose an indexed corollary from `pack_head_run` and `PackResult` retaining the caller’s original witnesses. Do not equate arbitrary ghost allocation names.

### Directly from C

Use [`EntryState`, `MemContract`, `BehFromState` and `Satisfies`](https://github.com/scidonia/lean-llvm/blob/dcfcb07491d200cde9179b59e044a0f49a3db722/LeanLLVM/Refinement/Relation.lean) for calls with initial memory. The empty-memory convenience entry point is unnecessary. Require a normal return within a proved budget and the indexed postcondition for every behaviour. Derive the safety and totality bridge. The existing $4n+3$ budget belongs to `emittedPack`. Give the Clang function its own bound.

Capture textual LLVM from a pinned Clang with a fixed target, data layout and flags. Try several optimisation levels and report every attempt. Begin with a scalar unsigned increment-by-two function to exercise the importer. Then validate an actual compaction loop. Map its entry arguments, relate the loop’s SSA values and memory to $i,k,x,d$, and prove its exit establishes $F$. Unsupported compiler output is a finding about the fragment.

**Audit the raw IR before any lossy parsing.** The inspected [parser](https://github.com/scidonia/lean-llvm/blob/dcfcb07491d200cde9179b59e044a0f49a3db722/LeanLLVM/Parser.lean) can discard arithmetic flags and some `inbounds` information. For example, [`add nuw`](https://llvm.org/docs/LangRef.html#add-instruction) can produce poison on unsigned overflow. A proof for modular addition alone cannot discharge that obligation. Implement a strict allowlist or carry the extra conditions through to proof. Cover attributes, alignment, alias metadata, pointer validity, poison, `undef`, intrinsics and layout. Reject anything with unaccounted semantics. If a normaliser intervenes, prove the needed refinement or limit the claim to the normalised artefact.

### Use the result twice

Prove `pack_paths_agree` for the two transported specifications on $D$. Then prove `pack_candidates_agree` for the actual pair of functions. Factor [`pack_finished_sum_composes`](https://github.com/scidonia/zigolean/blob/0092d2110362f4f168e01266a33868613e96b864/Zigolean/Lowering/Pack/Compose.lean) through an interface saying that the returned length identifies the readable, ordered prefix at the caller’s destination. Instantiate that theorem twice with the same `sumBytesFunction` and the respective final memories. Prove the same sum under the client’s arithmetic semantics. Keep the existing negative result about reading $k+1$ bytes under the original weaker initialisation assumptions. On our narrower domain, use $k=c$ to test an out-of-range extra read.

## 7. Make the graph earn its keep

The easiest way to fake this experiment is to write three versions of the same postcondition by hand. Require a reusable translation on at least a small family of contracts. Parameterise over a pure buffer transformer $G$ with an output-length bound and a proof that equal public inputs give equal outputs. Interpret its reads, writes, returned length and preserved suffix through each native adapter. Prove the path law for arbitrary such $G$. Then instantiate it with $F$ above, using its prefix function $x\mapsto u$ as $G$.

For a concrete proof of the law, define a relation $B_{ij}$ between representations of a call and a relation $E_{ij}$ between their completed calls. Include the starts in the completed calls. On the common domain, show

$$
B_{CL}(s,t)\iff \exists z.\ B_{CZ}(s,z)\land B_{ZL}(z,t)
$$

after projecting to the agreed public interface, and prove the analogous result for $E$. Here $C,Z,L$ denote the three models. The reverse implication needs functionality of the public view of the middle representation. The forward implication needs a construction of a compatible Zig witness. If concrete layouts differ, perform the comparison on public views with explicit realisation lemmas back to each route. Do not silently substitute equality of abstract lists for a missing placement proof. Keep these relations independent of which programs happen to pass validation.

The second experiment should change something material. Ask an agent for a two-at-a-time compactor with an odd-length tail. Freeze $F$, the adapters, the path theorem and the client proof. Only the implementation certificate should need work. Then change $G$ to keep bytes above a threshold to check that the graph law really was generic. Record edits to shared code, proof lines and agent retries separately from generation time and Lean checking time. A single kernel demonstrates feasibility. Reuse under change is the test of the design.

## 8. Acceptance and falsification

Every run gets one status. **Accepted** means the declared theorem checked for the bound artefact at the stated trust boundary. **Unsupported** names a missing language feature or representation. **Unproved** includes timeouts and open obligations. **Refuted** requires a witnessed violation. Separate generation failures from proof failures.

| Challenge | Expected evidence |
|---|---|
| Empty, all-zero, all-nonzero, repeated bytes, exact capacity and spare capacity | Concrete checks plus a universal proof on the declared domain. |
| Reverse two retained bytes, change a retained byte, corrupt the suffix, or write to the source | Exhibit the first differing observation or frame violation. |
| Implement constant zero, spin, or fault on a legal input | Refute output correctness, termination or safety respectively. |
| Require extra capacity or silently exclude zero-length input | A coverage failure with a legal source witness. |
| Overlap the two allocations or supply insufficient capacity | Reject at the advertised boundary. These calls are outside the first theorem. |
| Supply an unmodelled IR flag, stale candidate hash or changed store | Stop before acceptance. A failure to bind the artefact is distinct from a semantic counterexample. |

Keep a machine-readable manifest per run with exact input and output bytes or content-addressed paths, source revision, compiler version, command, target layout, dependency revisions, accepted fragment, contract and domain identifiers, adapter versions, route, theorem names, status, assumptions and replay command. Hashing identifies bytes. The parsing and elaboration argument connects them to the theorem.

In CI, replay frozen candidates without calling the oracle. Audit exported theorems with `#print axioms` and the repositories’ own checks. Reject proof holes, new unchecked axioms, hidden native evaluation trust and vacuous domains. Report front-end, model and external-call assumptions explicitly. Keep native differential tests as diagnostics. Machine code, the linker, arbitrary C, arbitrary Zig, concurrency, exceptions and general contextual equivalence remain outside this first result.

## 9. Order of work

1. **Open the integration package.** Pin the three dependencies, build the smoke imports and inventory the exact trust boundary. Add a clean replay command to the README. Check the existing Zig → LLVM pack proof before changing a pin.
2. **Get one vertical result.** Land the C source theorem and the Zig control adapter. Produce and check a Zig candidate from the pinned C input. Publish a counterexample for the reversed-prefix mutant. This is the first useful stopping point for a C-to-Zig demonstration.
3. **Prove the graph law.** Upstream the placement, frame and input-indexed lemmas. Prove the generic two-path contract theorem. Instantiate the route via Zig on a candidate whose lowering is established.
4. **Validate the independent LLVM output.** Land the strict importer and scalar test, then prove a Clang-produced compactor. If blocked, report the exact unsupported construct and retain the independent C-to-Zig result. A hand-written LLVM fixture cannot close this milestone.
5. **Demonstrate compositionality.** Replay both implementations with the unchanged consumer. Run the change experiments and publish the rejection table, proof dependencies and measured effort.

Run the native checks for each affected checkout. In SeaLean use `nix develop "path:$PWD" -c lake build SealeanCore`, then build `SealeanAll` and run `bash tests/checks/axioms.sh` in the same environment. In Zigolean use `nix develop -c lake build` and its prescribed manifest generator. In lean-llvm run the default build and `nix develop -c lake build LeanLLVMTest`. Add the combined build and negative controls in the new repository.

**The claim to aim for.** We proved a property of a C procedure, transported its specification along two routes, accepted particular implementations proposed by untrusted tools, and ran the same verified client against both. We can identify the exact proof that must change when an implementation changes.

This builds on [translation validation](https://link.springer.com/chapter/10.1007/BFb0054170) and the use of checked external choices in [CompCert’s register allocation](https://compcert.org/doc/html/compcert.backend.Allocation.html). The research question is whether carrying an extensional, resource-sensitive type across several languages makes replacement and subsequent reasoning substantially cheaper. Measure that claim separately from soundness.
