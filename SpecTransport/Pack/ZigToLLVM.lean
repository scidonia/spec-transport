/-
The bridge between Zigolean's lowering of `packNonzero` and the LeanLLVM
adapter: placement turns a placed heap into the LLVM initial representation,
and the lowering postcondition yields the neutral LLVM decode.
-/

import SpecTransport.Pack.LLVM
import SpecTransport.Pack.Zig
import SpecTransport.Pack.Spec
import Zigolean.Lowering.Pack.Equality
import Zigolean.Lowering.Pack.Loop
import Zigolean.Lowering.Rel.Placement
import Zigolean.Theory.Source.Basic

namespace SpecTransport.Pack

open LeanLLVM
open Zigolean.Core (AllocId)
open Zigolean.Semantics.Model (Alloc)
open Zigolean.Lowering.Pack
open Zigolean.Lowering.Rel
open Zigolean.Theory.Source

private theorem readBytes_eq_some_of_pointwise {m : Mem} {addr n : Nat}
    {bs : List UInt8} (hlen : bs.length = n)
    (h : ∀ k, k < n → readByte m (addr + k) = some (bs.getD k 0)) :
    readBytes m addr n = some bs := by
  induction n generalizing addr bs with
  | zero =>
      cases bs with
      | nil => rfl
      | cons b rest => simp at hlen
  | succ n ih =>
      cases bs with
      | nil => simp at hlen
      | cons b rest =>
          have hlen' : rest.length = n := by simpa using hlen
          have hb : readByte m addr = some b := by
            have h0 := h 0 (Nat.succ_pos n)
            simpa using h0
          have hrest : readBytes m (addr + 1) n = some rest := by
            apply ih hlen'
            intro k hk
            have hk' := h (k + 1) (Nat.succ_lt_succ hk)
            have haddr : addr + 1 + k = addr + (k + 1) := by omega
            rw [haddr]
            simpa using hk'
          simp only [readBytes, hb, hrest]

private theorem bitVec_ofNat_inj {a b : Nat} (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have hto := congrArg BitVec.toNat h
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hto

private theorem uint64_bitVec_ofNat (n : Nat) :
    BitVec.ofNat 64 (UInt64.ofNat n).toNat = BitVec.ofNat 64 n := by
  apply BitVec.toNat_inj.1
  simp [BitVec.toNat_ofNat]

private theorem llvmArgs_eq_packArgs {bS bD n m : Nat}
    {pl : Placement} {srcId dstId srcLen dstLen : Nat}
    (h : llvmArgs bS bD n m = packArgs pl srcId dstId srcLen dstLen) :
    bS = pl.base srcId ∧ bD = pl.base dstId ∧
      BitVec.ofNat 64 n = BitVec.ofNat 64 srcLen ∧
      BitVec.ofNat 64 m = BitVec.ofNat 64 dstLen := by
  simp only [llvmArgs, packArgs] at h
  injection h with h1 hrest1
  injection hrest1 with h2 hrest2
  injection hrest2 with h3 hrest3
  injection hrest3 with h4 _
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using h1
  · simpa using h3
  · simpa using h2
  · simpa using h4

private theorem countNZ_congr (f g : Nat → UInt8) (i : Nat)
    (h : ∀ j, j < i → f j = g j) : countNZ f i = countNZ g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      have hfi : f i = g i := h i (Nat.lt_succ_self i)
      have hprev := ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self i)))
      by_cases hz : f i = 0
      · have hgz : g i = 0 := by rw [← hfi]; exact hz
        rw [countNZ_succ_zero f i hz, countNZ_succ_zero g i hgz, hprev]
      · have hgz : g i ≠ 0 := by
          intro hg
          apply hz
          rw [hfi]
          exact hg
        rw [countNZ_succ_pos f i hz, countNZ_succ_pos g i hgz, hprev]

private theorem nthNZ_congr (f g : Nat → UInt8) :
    ∀ (i : Nat), (∀ j, j < i → f j = g j) → ∀ k,
      nthNZ f i k = nthNZ g i k := by
  intro i
  induction i with
  | zero => intro _ k; rfl
  | succ i ih =>
      intro h k
      have hfi : f i = g i := h i (Nat.lt_succ_self i)
      have hprev : ∀ j, j < i → f j = g j :=
        fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self i))
      have hc : countNZ f i = countNZ g i := countNZ_congr f g i hprev
      have hrec : ∀ k, nthNZ f i k = nthNZ g i k := ih hprev
      simp only [nthNZ, hfi, hc, hrec]

private theorem packF_count_lt {p : PackInput} (hp : PackDomain p) :
    (packF p).1 < 2 ^ 64 := by
  have hle : (packF p).1 ≤ p.1.length := by
    change (retained p.1).length ≤ p.1.length
    exact List.length_filter_le (fun b : UInt8 => b != 0) p.1
  have hsrc64 : p.1.length < 2 ^ 64 := hp.2.1
  omega

private theorem retained_length_le_dst {p : PackInput} (hp : PackDomain p) :
    (retained p.1).length ≤ p.2.length := by
  have hle : (retained p.1).length ≤ p.1.length :=
    List.length_filter_le (fun b : UInt8 => b != 0) p.1
  have hcap : p.1.length ≤ p.2.length := hp.1
  omega

private theorem packF_dst_length {p : PackInput} (hp : PackDomain p) :
    (packF p).2.2.length = p.2.length := by
  have hk := retained_length_le_dst hp
  simp [packF, List.length_append, List.length_drop]
  omega

private theorem packF_dst_getD_lt {p : PackInput} {j : Nat}
    (hj : j < (retained p.1).length) :
    (packF p).2.2.getD j 0 = (retained p.1).get ⟨j, hj⟩ := by
  simp only [packF]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
    List.getElem?_eq_getElem hj]
  simp

private theorem packF_dst_getD_ge {p : PackInput} {j : Nat}
    (hj : (retained p.1).length ≤ j) (_hjd : j < p.2.length) :
    (packF p).2.2.getD j 0 = p.2.getD j 0 := by
  simp only [packF, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right hj, List.getElem?_drop, Nat.add_sub_of_le hj]

theorem llvmRepresent_of_placed {p : PackInput} {s : LLVMState}
    {srcId dstId : Nat} {base : AllocId → Option Alloc} {placement : Placement}
    (hargs : s.1 = packArgs placement srcId dstId p.1.length p.2.length)
    (hpl : Placed (heapAt srcId dstId p.1.length p.2.length
      (bytesOf p.1) (bytesOf p.2) (fun _ => true) 0 0 base) placement s.2.1)
    (hdist : srcId ≠ dstId)
    (hbase : placement.base srcId ≠ placement.base dstId) : llvmRepresent p s := by
  have hlookSrc : (heapAt srcId dstId p.1.length p.2.length
      (bytesOf p.1) (bytesOf p.2) (fun _ => true) 0 0 base).lookup srcId =
      some (srcAlloc p.1.length (bytesOf p.1)) :=
    heapAt_lookup_src srcId dstId p.1.length p.2.length
      (bytesOf p.1) (bytesOf p.2) (fun _ => true) 0 0 base
  have hlookDst : (heapAt srcId dstId p.1.length p.2.length
      (bytesOf p.1) (bytesOf p.2) (fun _ => true) 0 0 base).lookup dstId =
      some (dstAlloc p.2.length (bytesOf p.1) (bytesOf p.2) (fun _ => true) 0 0) :=
    heapAt_lookup_dst srcId dstId p.1.length p.2.length
      (bytesOf p.1) (bytesOf p.2) (fun _ => true) 0 0 base (Ne.symm hdist)
  have hmemSrc : srcId ∈ placement.live := (hpl.covers srcId).mpr ⟨_, hlookSrc⟩
  have hmemDst : dstId ∈ placement.live := (hpl.covers dstId).mpr ⟨_, hlookDst⟩
  have hargs' : s.1 = llvmArgs (placement.base srcId) (placement.base dstId)
      p.1.length p.2.length := by
    simpa [packArgs, llvmArgs] using hargs
  refine ⟨placement.base srcId, placement.base dstId, hbase, ?_, hargs', ?_, ?_⟩
  · intro i j hi hj
    exact hpl.separated srcId dstId (srcAlloc p.1.length (bytesOf p.1))
      (dstAlloc p.2.length (bytesOf p.1) (bytesOf p.2) (fun _ => true) 0 0)
      hmemSrc hmemDst hdist hlookSrc hlookDst i
      (by simpa [srcAlloc] using hi) j (by simpa [dstAlloc] using hj)
  · apply readBytes_eq_some_of_pointwise rfl
    intro k hk
    have hb := hpl.bytes srcId (srcAlloc p.1.length (bytesOf p.1)) hmemSrc hlookSrc k
      (by simpa [srcAlloc] using hk)
    simpa [srcAlloc, bytesOf, hk] using hb
  · apply readBytes_eq_some_of_pointwise rfl
    intro k hk
    have hb := hpl.bytes dstId
      (dstAlloc p.2.length (bytesOf p.1) (bytesOf p.2) (fun _ => true) 0 0)
      hmemDst hlookDst k (by simpa [dstAlloc] using hk)
    simpa [dstAlloc, dstBytes, dstInit, bytesOf, hk] using hb

private theorem packPreState_of_llvmRepresent {p : PackInput} {s : LLVMState}
    (hp : PackDomain p) (hrep : llvmRepresent p s) :
    PackPreState s.1 s.2.1 s.2.2 := by
  obtain ⟨bS, bD, hbne, hbdisj, hsargs, hreadS, hreadD⟩ := hrep
  let pl : Placement := ⟨fun id => if id = 0 then bS else bD, [0, 1]⟩
  let base : AllocId → Option Alloc := fun _ => none
  let f : Nat → UInt8 := bytesOf p.1
  let g : Nat → UInt8 := bytesOf p.2
  let di : Nat → Bool := fun _ => true
  have hpre : PackPre 0 1 p.1.length p.2.length :=
    ⟨by decide, hp.1, hp.2.1, hp.2.2.1⟩
  have hargs : s.1 = packArgs pl 0 1 p.1.length p.2.length := by
    simpa [pl, packArgs, llvmArgs] using hsargs
  have hlook0 : (heapAt 0 1 p.1.length p.2.length f g di 0 0 base).lookup 0 =
      some (srcAlloc p.1.length f) := by
    simp [heapAt, Zigolean.Semantics.Model.Heap.lookup]
  have hlook1 : (heapAt 0 1 p.1.length p.2.length f g di 0 0 base).lookup 1 =
      some (dstAlloc p.2.length f g di 0 0) := by
    simp [heapAt, Zigolean.Semantics.Model.Heap.lookup]
  have hplaced : Placed (heapAt 0 1 p.1.length p.2.length f g di 0 0 base)
      pl s.2.1 := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      by_cases hx0 : x = 0
      · subst hx0
        simp [pl, heapAt, Zigolean.Semantics.Model.Heap.lookup]
      · by_cases hx1 : x = 1
        · subst hx1
          simp [pl, heapAt, Zigolean.Semantics.Model.Heap.lookup]
        · have hmem : ¬ x ∈ pl.live := by simp [pl, hx0, hx1]
          have hlook : (heapAt 0 1 p.1.length p.2.length f g di 0 0 base).lookup x =
              none := by
            simp [heapAt, Zigolean.Semantics.Model.Heap.lookup, hx0, hx1, base]
          constructor
          · intro h; exact absurd h hmem
          · intro h
            obtain ⟨a, ha⟩ := h
            rw [hlook] at ha
            cases ha
    · intro id id' a a' hid hid' hne ha ha' i hi j hj
      have hid0 : id = 0 ∨ id = 1 := by simpa [pl] using hid
      have hid'0 : id' = 0 ∨ id' = 1 := by simpa [pl] using hid'
      rcases hid0 with h0 | h1
      · subst id
        rcases hid'0 with h0' | h1'
        · subst id'
          exact absurd rfl hne
        · subst id'
          have ha0 : a = srcAlloc p.1.length f := by
            rw [hlook0] at ha
            exact (Option.some.inj ha).symm
          have ha'0 : a' = dstAlloc p.2.length f g di 0 0 := by
            rw [hlook1] at ha'
            exact (Option.some.inj ha').symm
          have hi' : i < p.1.length := by simpa [ha0, srcAlloc] using hi
          have hj' : j < p.2.length := by simpa [ha'0, dstAlloc] using hj
          simpa [pl] using hbdisj i j hi' hj'
      · subst id
        rcases hid'0 with h0' | h1'
        · subst id'
          have ha0 : a = dstAlloc p.2.length f g di 0 0 := by
            rw [hlook1] at ha
            exact (Option.some.inj ha).symm
          have ha'0 : a' = srcAlloc p.1.length f := by
            rw [hlook0] at ha'
            exact (Option.some.inj ha').symm
          have hi' : i < p.2.length := by simpa [ha0, dstAlloc] using hi
          have hj' : j < p.1.length := by simpa [ha'0, srcAlloc] using hj
          intro h
          exact hbdisj j i hj' hi' h.symm
        · subst id'
          exact absurd rfl hne
    · intro id a hid ha i hi
      have hid0 : id = 0 ∨ id = 1 := by simpa [pl] using hid
      rcases hid0 with h0 | h1
      · subst id
        have ha0 : a = srcAlloc p.1.length f := by
          rw [hlook0] at ha
          exact (Option.some.inj ha).symm
        subst ha0
        have hi' : i < p.1.length := by simpa [srcAlloc] using hi
        have hread := readByte_of_readBytes (m := s.2.1)
          (addr := bS) (n := p.1.length) (bs := p.1) hreadS (k := i) hi'
        simpa [pl, f, srcAlloc, bytesOf, hi'] using hread
      · subst id
        have ha0 : a = dstAlloc p.2.length f g di 0 0 := by
          rw [hlook1] at ha
          exact (Option.some.inj ha).symm
        subst ha0
        have hi' : i < p.2.length := by simpa [dstAlloc] using hi
        have hread := readByte_of_readBytes (m := s.2.1)
          (addr := bD) (n := p.2.length) (bs := p.2) hreadD (k := i) hi'
        simpa [pl, g, di, dstAlloc, dstBytes, dstInit, bytesOf, hi'] using hread
  refine ⟨pl, 0, 1, p.1.length, p.2.length, f, g, di, base,
    hpre, hp.2.2.2, hargs, hplaced⟩

theorem llvm_neutralDecode_of_PackFinished {p : PackInput} {s : LLVMState}
    {o : LLVMOutcome} (hp : PackDomain p) (hrep : llvmRepresent p s)
    (hfin : PackFinished s.1 s.2.1 o.1 o.2) :
    llvmNeutralDecode p s o (packF p) := by
  obtain ⟨bS, bD, hbne, hbdisj, hsargs, hreadS, hreadD⟩ := hrep
  obtain ⟨pl, srcId, dstId, srcLen, dstLen, f, g, di, base,
    hpre, _hsrcLen63, hargs, hplaced0, hv, _hplaced1, hpref, hsuff, hsrcByte,
    hframe⟩ := hfin
  have hlist : llvmArgs bS bD p.1.length p.2.length =
      packArgs pl srcId dstId srcLen dstLen := hsargs.symm.trans hargs
  obtain ⟨hbS, hbD, hlenS, hlenD⟩ := llvmArgs_eq_packArgs hlist
  have hsrcLenEq : p.1.length = srcLen :=
    bitVec_ofNat_inj hp.2.1 hpre.srcLenLt hlenS
  have hdstLenEq : p.2.length = dstLen :=
    bitVec_ofNat_inj hp.2.2.1 hpre.dstLenLt hlenD
  subst bS
  subst bD
  have hsrcLenEq' : srcLen = p.1.length := hsrcLenEq.symm
  subst srcLen
  have hdstLenEq' : dstLen = p.2.length := hdstLenEq.symm
  subst dstLen
  have hlookSrc : (heapAt srcId dstId p.1.length p.2.length f g di 0 0 base).lookup srcId =
      some (srcAlloc p.1.length f) :=
    heapAt_lookup_src srcId dstId p.1.length p.2.length f g di 0 0 base
  have hmemSrc : srcId ∈ pl.live := (hplaced0.covers srcId).mpr ⟨_, hlookSrc⟩
  have hlookDst : (heapAt srcId dstId p.1.length p.2.length f g di 0 0 base).lookup dstId =
      some (dstAlloc p.2.length f g di 0 0) :=
    heapAt_lookup_dst srcId dstId p.1.length p.2.length f g di 0 0 base
      (Ne.symm hpre.distinct)
  have hmemDst : dstId ∈ pl.live := (hplaced0.covers dstId).mpr ⟨_, hlookDst⟩
  have hf : ∀ j, j < p.1.length → f j = p.1.getD j 0 := by
    intro j hj
    have hb := hplaced0.bytes srcId (srcAlloc p.1.length f) hmemSrc hlookSrc j
      (by simpa [srcAlloc] using hj)
    have hb' : readByte s.2.1 (pl.base srcId + j) = some (f j) := by
      simpa [srcAlloc, hj] using hb
    have hr := readByte_of_readBytes (m := s.2.1) (addr := pl.base srcId)
      (n := p.1.length) (bs := p.1) hreadS (k := j) hj
    exact Option.some.inj (hb'.symm.trans hr)
  have hgdi : ∀ j, j < p.2.length → di j = true ∧ g j = p.2.getD j 0 := by
    intro j hj
    have hb := hplaced0.bytes dstId (dstAlloc p.2.length f g di 0 0) hmemDst
      hlookDst j (by simpa [dstAlloc] using hj)
    have hb' : readByte s.2.1 (pl.base dstId + j) =
        (if di j then some (g j) else none) := by
      simpa [dstAlloc, dstBytes, dstInit, hj] using hb
    have hr := readByte_of_readBytes (m := s.2.1) (addr := pl.base dstId)
      (n := p.2.length) (bs := p.2) hreadD (k := j) hj
    have hsome : (if di j then some (g j) else none) = some (p.2.getD j 0) :=
      hb'.symm.trans hr
    cases hdj : di j with
    | false =>
        simp [hdj] at hsome
    | true =>
        rw [hdj] at hsome
        have hsome' : some (g j) = some (p.2.getD j 0) := by simpa using hsome
        exact ⟨rfl, Option.some.inj hsome'⟩
  have hcount : countNZ f p.1.length = (retained p.1).length := by
    have hbeq : ∀ j, j < p.1.length → f j = bytesOf p.1 j := by
      intro j hj
      simpa [bytesOf] using hf j hj
    calc
      countNZ f p.1.length = countNZ (bytesOf p.1) p.1.length :=
        countNZ_congr f (bytesOf p.1) p.1.length hbeq
      _ = (retained (p.1.take p.1.length)).length :=
        countNZ_eq_retained_length p.1 p.1.length (Nat.le_refl _)
      _ = (retained p.1).length := by rw [List.take_length]
  have hnth : ∀ j (hj : j < (retained p.1).length),
      nthNZ f p.1.length j = (retained p.1).get ⟨j, hj⟩ := by
    intro j hj
    have hbeq : ∀ k, k < p.1.length → f k = (fun l => p.1.getD l 0) k := by
      intro k hk
      simpa [bytesOf] using hf k hk
    rw [nthNZ_congr f (fun k => p.1.getD k 0) p.1.length hbeq j]
    have hjTake : j < (retained (p.1.take p.1.length)).length := by simpa using hj
    have hlemma := nthNZ_eq_retained_get p.1 p.1.length j
      (Nat.le_refl _) hjTake
    rw [hlemma]
    have hget : (retained (p.1.take p.1.length)).get ⟨j, hjTake⟩ =
        (retained p.1).get ⟨j, hj⟩ := by
      simp
    rw [hget]
  have hdstFinal : ∀ j, j < p.2.length →
      readByte o.2 (pl.base dstId + j) = some ((packF p).2.2.getD j 0) := by
    intro j hj
    by_cases hlt : j < (retained p.1).length
    · have hjcount : j < countNZ f p.1.length := by rwa [hcount]
      have hb := hpref j hjcount
      have hval : nthNZ f p.1.length j = (retained p.1).get ⟨j, hlt⟩ :=
        hnth j hlt
      have hpfd : (packF p).2.2.getD j 0 = (retained p.1).get ⟨j, hlt⟩ :=
        packF_dst_getD_lt hlt
      rw [hb, hval, hpfd]
    · have hge : (retained p.1).length ≤ j := Nat.le_of_not_gt hlt
      have hjcount : countNZ f p.1.length ≤ j := by rwa [hcount]
      have hb := hsuff j hjcount hj
      have hgm := hgdi j hj
      have hpfd := packF_dst_getD_ge hge hj
      rw [hb, hpfd]
      simp [hgm.1, hgm.2]
  have hreadSrcFinal : readBytes o.2 (pl.base srcId) p.1.length = some p.1 := by
    apply readBytes_eq_some_of_pointwise rfl
    intro j hj
    have hb := hsrcByte j hj
    have hfj : f j = p.1.getD j 0 := hf j hj
    simpa [hfj] using hb
  have hreadDstFinal : readBytes o.2 (pl.base dstId) p.2.length =
      some (packF p).2.2 := by
    apply readBytes_eq_some_of_pointwise (packF_dst_length hp)
    intro j hj
    exact hdstFinal j hj
  have hretValue : o.1 = some (.int 64 (BitVec.ofNat 64 (packF p).1)) := by
    rw [hv, hcount]
    change some (scalarTarget (.usize (UInt64.ofNat (retained p.1).length))) =
      some (.int 64 (BitVec.ofNat 64 (retained p.1).length))
    simp only [scalarTarget]
    rw [uint64_bitVec_ofNat]
  refine ⟨pl.base srcId, pl.base dstId, hbne, hbdisj, hsargs, hreadS, hreadD,
    packF_count_lt hp, hretValue, rfl, packF_dst_length hp,
    hreadSrcFinal, hreadDstFinal, hframe⟩

private theorem llvmNeutralDecode_of_returns {p : PackInput} {s : LLVMState}
    {o : LLVMOutcome} (hp : PackDomain p) (hrep : llvmRepresent p s)
    (hret : llvmReturns emittedPack s o) :
    llvmNeutralDecode p s o (packF p) := by
  obtain ⟨n, hrun⟩ := hret
  have hpre := packPreState_of_llvmRepresent hp hrep
  have hsat := pack_satisfies
  unfold LeanLLVM.Refinement.Satisfies at hsat
  obtain ⟨_, hpost⟩ := hsat s.1 s.2.1 s.2.2 hpre
  have hbeh : LeanLLVM.Refinement.BehFromState noCalls emittedPack
      (LeanLLVM.Refinement.EntryState emittedPack s.1 s.2.1 s.2.2)
      (.ret o.1 o.2) :=
    Or.inr ⟨n, by simpa [llvmEntry] using hrun⟩
  have hposto := hpost (.ret o.1 o.2) hbeh
  have hfin : PackFinished s.1 s.2.1 o.1 o.2 := by
    cases hov : o.1 with
    | none =>
        rw [hov] at hposto
        change False at hposto
        exact hposto.elim
    | some w =>
        rw [hov] at hposto
        change PackFinished s.1 s.2.1 (some w) o.2 at hposto
        simpa [hov] using hposto
  exact llvm_neutralDecode_of_PackFinished hp hrep hfin

private theorem llvmRepresent_llvmPackState (p : PackInput) :
    llvmRepresent p (llvmPackState p) := by
  refine ⟨1, 2 + p.1.length, ?_, ?_, rfl, ?_, ?_⟩
  · omega
  · intro i j hi hj
    omega
  · rw [llvmPackState, llvmInitMem]
    rw [readBytes_writeBytes_below (writeBytes [] 1 p.1) p.2 p.1.length 1
      (2 + p.1.length) (by omega)]
    exact readBytes_writeBytes_same [] p.1 (addr := 1)
  · rw [llvmPackState, llvmInitMem]
    exact readBytes_writeBytes_same (writeBytes [] 1 p.1) p.2 (addr := 2 + p.1.length)

theorem llvmPack_witness :
    let s := llvmPackState ([7,0,9],[40,41,42,43])
    (∃ m : Mem, runFuel noCalls 15 emittedPack (llvmEntry emittedPack s) =
        some (.ret (some (.int 64 (BitVec.ofNat 64 2))) m) ∧
      llvmNeutralDecode ([7,0,9],[40,41,42,43]) s
        (some (.int 64 (BitVec.ofNat 64 2)), m)
        (packF ([7,0,9],[40,41,42,43]))) ∧
    let e := llvmPackState ([],[])
    (∃ m : Mem, runFuel noCalls 3 emittedPack (llvmEntry emittedPack e) =
        some (.ret (some (.int 64 (BitVec.ofNat 64 0))) m) ∧
      llvmNeutralDecode ([],[]) e
        (some (.int 64 (BitVec.ofNat 64 0)), m) (packF ([],[]))) := by
  dsimp only
  constructor
  · let m1 : Mem := [(1, 7), (2, 0), (3, 9), (5, 7), (6, 9), (7, 42), (8, 43)]
    have hrun : runFuel noCalls 15 emittedPack
        (llvmEntry emittedPack (llvmPackState ([7,0,9],[40,41,42,43]))) =
        some (.ret (some (.int 64 (BitVec.ofNat 64 2))) m1) := by decide
    refine ⟨m1, hrun, ?_⟩
    exact llvmNeutralDecode_of_returns
      (p := ([7,0,9],[40,41,42,43]))
      (s := llvmPackState ([7,0,9],[40,41,42,43]))
      (o := (some (.int 64 (BitVec.ofNat 64 2)), m1))
      (by unfold PackDomain; decide) (llvmRepresent_llvmPackState _) ⟨15, hrun⟩
  · let m0 : Mem := []
    have hrun : runFuel noCalls 3 emittedPack
        (llvmEntry emittedPack (llvmPackState ([],[]))) =
        some (.ret (some (.int 64 (BitVec.ofNat 64 0))) m0) := by decide
    refine ⟨m0, hrun, ?_⟩
    exact llvmNeutralDecode_of_returns
      (p := ([],[]))
      (s := llvmPackState ([],[]))
      (o := (some (.int 64 (BitVec.ofNat 64 0)), m0))
      (by unfold PackDomain; decide) (llvmRepresent_llvmPackState _) ⟨3, hrun⟩

theorem llvmPack_realises :
    SpecTransport.Pack.llvmPackModel.Realises SpecTransport.Pack.packSpec
      Zigolean.Lowering.Pack.emittedPack := by
  intro p s hp hrep
  have hpre := packPreState_of_llvmRepresent hp hrep
  have hsat := pack_satisfies
  unfold LeanLLVM.Refinement.Satisfies at hsat
  obtain ⟨hex, hpost⟩ := hsat s.1 s.2.1 s.2.2 hpre
  refine ⟨?_, ?_⟩
  · obtain ⟨v, m, hrun⟩ := hex
    have hbeh : LeanLLVM.Refinement.BehFromState noCalls emittedPack
        (LeanLLVM.Refinement.EntryState emittedPack s.1 s.2.1 s.2.2)
        (.ret v m) :=
      Or.inr ⟨liftedPackContract.budget s.1 s.2.1, hrun⟩
    have hposto := hpost (.ret v m) hbeh
    cases v with
    | none =>
        change False at hposto
        exact hposto.elim
    | some w =>
        change PackFinished s.1 s.2.1 (some w) m at hposto
        refine ⟨⟨liftedPackContract.budget s.1 s.2.1, w, m, ?_⟩, ?_⟩
        · simpa [llvmEntry] using hrun
        · intro n o hruno
          have hbeh' : LeanLLVM.Refinement.BehFromState noCalls emittedPack
              (LeanLLVM.Refinement.EntryState emittedPack s.1 s.2.1 s.2.2) o :=
            Or.inr ⟨n, by simpa [llvmEntry] using hruno⟩
          have hposto' := hpost o hbeh'
          cases o with
          | ub =>
              change False at hposto'
              exact hposto'.elim
          | ret vo mo =>
              cases vo with
              | none =>
                  change False at hposto'
                  exact hposto'.elim
              | some w' =>
                  exact ⟨w', mo, rfl⟩
  · intro o hret
    exact llvmNeutralDecode_of_returns hp hrep hret

end SpecTransport.Pack
