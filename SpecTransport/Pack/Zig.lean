/-
The Zigolean control adapter for `packSpec`: representation and decoding of
the two-slice kernel heap, the all-maximal-run predicate, and the adapter
model.
-/

import SpecTransport.Core.Interface
import SpecTransport.Pack.Spec
import SpecTransport.Core.Correspondence
import Zigolean.Theory.Source.PackNonzero
import Zigolean.Theory.Source.Contracts.PackNonzero
import Zigolean.Semantics.Exec.Config
import Zigolean.Semantics.Exec.Step

namespace SpecTransport.Pack

open Zigolean.Core (AllocId Stmt Func)
open Zigolean.Semantics.Model
open Zigolean.Semantics.Exec
open Zigolean.Theory.Source

abbrev ZigState := Env × Heap
abbrev ZigOutcome := Value × Heap
def bytesOf (x : List UInt8) : Nat → UInt8 := fun j => x.getD j 0

def zigRepresent (p : PackInput) (s : ZigState) : Prop :=
  ∃ (srcId dstId : AllocId) (base : AllocId → Option Alloc),
    srcId ≠ dstId ∧
    s.1 = kernelEnv (srcDesc srcId p.1.length) (dstDesc dstId p.2.length) ∧
    s.2 = heapAt srcId dstId p.1.length p.2.length
            (bytesOf p.1) (bytesOf p.2) (fun _ => true) 0 0 base

/-- Every finite run from `c` is either a running configuration or the unique
normal return `(v, h)`; no halted or faulted terminal is reachable, and a
finite normal return exists. `TerminatesTo` excludes divergence by
determinism of `step`. -/
def ZigAllMaximalReturn (c : Config) (v : Value) (h : Heap) : Prop :=
  TerminatesTo c v h ∧
  (∀ (n : Nat) (c' : Config), Steps n c c' →
    (∃ st : Stmt, c'.ctrl = .run st) ∨
    (∃ l' : Env, c'.ctrl = .ret v ∧ c'.heap = h)) ∧
  (∀ (n : Nat) (c' : Config), Steps n c c' →
    c'.ctrl ≠ .done ∧ ∀ fl : Fault, c'.ctrl ≠ .faulted fl)

def zigConfig (m : Func) (l : Env) (h : Heap) : Config := ⟨l, h, .run m.body, []⟩
def zigTotalSafe (m : Func) (s : ZigState) : Prop :=
  ∃ v h, ZigAllMaximalReturn (zigConfig m s.1 s.2) v h
def zigReturns (m : Func) (s : ZigState) (o : ZigOutcome) : Prop :=
  TerminatesTo (zigConfig m s.1 s.2) o.1 o.2

def zigPackDecode (p : PackInput) (s : ZigState) (o : ZigOutcome) (y : PackOutcome) : Prop :=
  y = packF p ∧ ∃ (srcId dstId : AllocId) (base : AllocId → Option Alloc),
    s.1 = kernelEnv (srcDesc srcId p.1.length) (dstDesc dstId p.2.length) ∧
    s.2 = heapAt srcId dstId p.1.length p.2.length
            (bytesOf p.1) (bytesOf p.2) (fun _ => true) 0 0 base ∧
    o.1 = .scalar (.usize (UInt64.ofNat (retained p.1).length)) ∧
    (∀ (j : Nat) (hj : j < (retained p.1).length),
      Heap.byte? o.2 dstId j = some ((retained p.1).get ⟨j, hj⟩) ∧
      Heap.initialized o.2 dstId j = true) ∧
    (∀ j, (retained p.1).length ≤ j → j < p.2.length →
      Heap.byte? o.2 dstId j = some (p.2.getD j 0) ∧
      Heap.initialized o.2 dstId j = true) ∧
    (∀ j, j < p.1.length → Heap.byte? o.2 srcId j = some (p.1.getD j 0)) ∧
    (∀ id, id ≠ srcId → id ≠ dstId → o.2.lookup id = s.2.lookup id)

def zigNeutralDecode (p : PackInput) (s : ZigState) (o : ZigOutcome)
    (y : PackOutcome) : Prop :=
  ∃ (srcId dstId : AllocId) (base : AllocId → Option Alloc),
    srcId ≠ dstId ∧
    s.1 = kernelEnv (srcDesc srcId p.1.length) (dstDesc dstId p.2.length) ∧
    s.2 = heapAt srcId dstId p.1.length p.2.length
            (bytesOf p.1) (bytesOf p.2) (fun _ => true) 0 0 base ∧
    y.1 < 2 ^ 64 ∧
    o.1 = .scalar (.usize (UInt64.ofNat y.1)) ∧
    y.2.1.length = p.1.length ∧
    y.2.2.length = p.2.length ∧
    (∀ (j : Nat), j < p.1.length →
      Heap.byte? o.2 srcId j = some (y.2.1.getD j 0)) ∧
    (∀ (j : Nat), j < p.2.length →
      Heap.byte? o.2 dstId j = some (y.2.2.getD j 0)) ∧
    (∀ (j : Nat), j < p.2.length → Heap.initialized o.2 dstId j = true) ∧
    (∀ id, id ≠ srcId → id ≠ dstId → o.2.lookup id = s.2.lookup id)

private theorem kernelEnv_src_eq {a a' : AllocId} {n n' : Nat}
    {dst dst' : Zigolean.Core.SliceDesc}
    (h : kernelEnv (srcDesc a n) dst = kernelEnv (srcDesc a' n') dst') :
    a = a' := by
  simp only [kernelEnv] at h
  injection h with hb _
  have hval : Zigolean.Semantics.Exec.Value.slice (srcDesc a n) =
      Zigolean.Semantics.Exec.Value.slice (srcDesc a' n') :=
    congrArg Zigolean.Semantics.Exec.Binding.val hb
  injection hval with hdesc
  simpa [srcDesc] using congrArg Zigolean.Core.SliceDesc.alloc hdesc

private theorem kernelEnv_dst_eq {b b' : AllocId} {m m' : Nat}
    {src src' : Zigolean.Core.SliceDesc}
    (h : kernelEnv src (dstDesc b m) = kernelEnv src' (dstDesc b' m')) :
    b = b' := by
  simp only [kernelEnv] at h
  injection h with _ htail
  injection htail with hb _
  have hval : Zigolean.Semantics.Exec.Value.slice (dstDesc b m) =
      Zigolean.Semantics.Exec.Value.slice (dstDesc b' m') :=
    congrArg Zigolean.Semantics.Exec.Binding.val hb
  injection hval with hdesc
  simpa [dstDesc] using congrArg Zigolean.Core.SliceDesc.alloc hdesc

private theorem list_eq_of_getD_zero {l l' : List UInt8}
    (hlen : l.length = l'.length)
    (h : ∀ j, j < l.length → l.getD j 0 = l'.getD j 0) : l = l' := by
  apply List.ext_getElem
  · exact hlen
  · intro j hj hj'
    have hd := h j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at hd
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] at hd
    simpa using hd

private theorem uint64_ofNat_injective {a b : Nat} (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) (h : UInt64.ofNat a = UInt64.ofNat b) : a = b := by
  have hto := congrArg UInt64.toNat h
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hto
  exact hto

theorem zigNeutralDecode_unique {p : PackInput} {s : ZigState} {o : ZigOutcome}
    {y y' : PackOutcome} (h1 : zigNeutralDecode p s o y)
    (h2 : zigNeutralDecode p s o y') : y = y' := by
  obtain ⟨srcId1, dstId1, base1, hne1, hs1, hh1, hy1lt, ho1, hlen1a, hlen2a,
    hsrc1, hdst1, hinit1, hframe1⟩ := h1
  obtain ⟨srcId2, dstId2, base2, hne2, hs2, hh2, hy2lt, ho2, hlen1b, hlen2b,
    hsrc2, hdst2, hinit2, hframe2⟩ := h2
  have he : kernelEnv (srcDesc srcId1 p.1.length) (dstDesc dstId1 p.2.length) =
      kernelEnv (srcDesc srcId2 p.1.length) (dstDesc dstId2 p.2.length) :=
    hs1.symm.trans hs2
  have hsid : srcId1 = srcId2 := kernelEnv_src_eq he
  have hdid : dstId1 = dstId2 := kernelEnv_dst_eq he
  subst srcId2
  subst dstId2
  have hcount : y.1 = y'.1 := by
    have hscalar : Zigolean.Semantics.Exec.Value.scalar
          (.usize (UInt64.ofNat y.1)) =
        Zigolean.Semantics.Exec.Value.scalar
          (.usize (UInt64.ofNat y'.1)) :=
      ho1.symm.trans ho2
    injection hscalar with hcore
    injection hcore with hU
    exact uint64_ofNat_injective hy1lt hy2lt hU
  have hlist1 : y.2.1 = y'.2.1 := by
    apply list_eq_of_getD_zero (hlen1a.trans hlen1b.symm)
    intro j hj
    have hj' : j < p.1.length := by rwa [hlen1a] at hj
    have hb : some (y.2.1.getD j 0) = some (y'.2.1.getD j 0) :=
      (hsrc1 j hj').symm.trans (hsrc2 j hj')
    exact Option.some.inj hb
  have hlist2 : y.2.2 = y'.2.2 := by
    apply list_eq_of_getD_zero (hlen2a.trans hlen2b.symm)
    intro j hj
    have hj' : j < p.2.length := by rwa [hlen2a] at hj
    have hb : some (y.2.2.getD j 0) = some (y'.2.2.getD j 0) :=
      (hdst1 j hj').symm.trans (hdst2 j hj')
    exact Option.some.inj hb
  apply Prod.ext
  · exact hcount
  · apply Prod.ext
    · exact hlist1
    · exact hlist2

def zigPackModel : LanguageModel PackInput PackOutcome ZigState Func ZigOutcome where
  TotalSafe := zigTotalSafe
  Returns := zigReturns
  represent := zigRepresent
  decode := zigNeutralDecode
  decode_unique := by
    intro x s o y y' h1 h2
    exact zigNeutralDecode_unique h1 h2

private theorem countNZ_getD_eq_retained_length (x : List UInt8) (i : Nat) :
    Zigolean.Theory.Source.countNZ (fun j => x.getD j 0) i =
      (retained (x.take i)).length := by
  induction i with
  | zero => simp [Zigolean.Theory.Source.countNZ, retained]
  | succ i ih =>
      have htake : x.take (i + 1) = x.take i ++ (x[i]?).toList := List.take_add_one
      have hfd : x.getD i 0 = (x[i]?).getD 0 := List.getD_eq_getElem?_getD
      cases h : x[i]? with
      | none =>
          have hzero : (fun j => x.getD j 0) i = 0 := by
            show x.getD i 0 = 0
            rw [hfd, h]
            rfl
          rw [Zigolean.Theory.Source.countNZ_succ_zero _ i hzero]
          have htake' : x.take (i + 1) = x.take i := by
            rw [htake, h]
            simp
          rw [htake']
          exact ih
      | some a =>
          have hfval : (fun j => x.getD j 0) i = a := by
            show x.getD i 0 = a
            rw [hfd, h]
            rfl
          have htake' : x.take (i + 1) = x.take i ++ [a] := by
            rw [htake, h]
            simp
          by_cases ha : a = 0
          · have hzero : (fun j => x.getD j 0) i = 0 := by rw [hfval, ha]
            rw [Zigolean.Theory.Source.countNZ_succ_zero _ i hzero, ih, htake']
            simp [retained, ha]
          · have hpos : (fun j => x.getD j 0) i ≠ 0 := by
              intro h0
              apply ha
              rw [← hfval]
              exact h0
            rw [Zigolean.Theory.Source.countNZ_succ_pos _ i hpos, ih, htake']
            simp [retained, ha]

theorem countNZ_eq_retained_length (x : List UInt8) (i : Nat) (hi : i ≤ x.length) :
    Zigolean.Theory.Source.countNZ (fun j => x.getD j 0) i =
      (SpecTransport.Pack.retained (x.take i)).length :=
  countNZ_getD_eq_retained_length x i

private theorem nthNZ_getD_eq_retained_get (x : List UInt8) :
    ∀ (i j : Nat), (hj : j < (retained (x.take i)).length) →
      Zigolean.Theory.Source.nthNZ (fun k => x.getD k 0) i j =
        (retained (x.take i)).get ⟨j, hj⟩ := by
  intro i
  induction i with
  | zero =>
      intro j hj
      have h0 : j < 0 := by simpa [retained] using hj
      omega
  | succ i ih =>
      intro j hj
      have htake : x.take (i + 1) = x.take i ++ (x[i]?).toList := List.take_add_one
      have hfd : x.getD i 0 = (x[i]?).getD 0 := List.getD_eq_getElem?_getD
      cases h : x[i]? with
      | none =>
          have hzero : (fun k => x.getD k 0) i = 0 := by
            show x.getD i 0 = 0
            rw [hfd, h]
            rfl
          have htake' : x.take (i + 1) = x.take i := by
            rw [htake, h]
            simp
          have hj' : j < (retained (x.take i)).length := by rwa [htake'] at hj
          rw [Zigolean.Theory.Source.nthNZ_zero_step _ i j hzero]
          have hR : (retained (x.take (i + 1))).get ⟨j, hj⟩ =
              (retained (x.take i)).get ⟨j, hj'⟩ := by
            simpa using List.get_of_eq (congrArg retained htake') ⟨j, hj⟩
          rw [hR]
          exact ih j hj'
      | some a =>
          have hfval : (fun k => x.getD k 0) i = a := by
            show x.getD i 0 = a
            rw [hfd, h]
            rfl
          have htake' : x.take (i + 1) = x.take i ++ [a] := by
            rw [htake, h]
            simp
          by_cases ha : a = 0
          · have hzero : (fun k => x.getD k 0) i = 0 := by rw [hfval, ha]
            have hret : retained (x.take (i + 1)) = retained (x.take i) := by
              rw [htake']
              simp [retained, ha]
            have hj' : j < (retained (x.take i)).length := by rwa [← hret]
            rw [Zigolean.Theory.Source.nthNZ_zero_step _ i j hzero]
            have hR : (retained (x.take (i + 1))).get ⟨j, hj⟩ =
                (retained (x.take i)).get ⟨j, hj'⟩ := by
              simpa using List.get_of_eq hret ⟨j, hj⟩
            rw [hR]
            exact ih j hj'
          · have hpos : (fun k => x.getD k 0) i ≠ 0 := by
              intro h0
              apply ha
              rw [← hfval]
              exact h0
            have hret : retained (x.take (i + 1)) = retained (x.take i) ++ [a] := by
              rw [htake']
              simp [retained, List.filter_append, ha]
            have hcount : Zigolean.Theory.Source.countNZ (fun k => x.getD k 0) i =
                (retained (x.take i)).length :=
              countNZ_getD_eq_retained_length x i
            have hj_len : j < (retained (x.take i)).length + 1 := by
              have := hj
              rw [hret, List.length_append, List.length_singleton] at this
              exact this
            by_cases hlt : j < (retained (x.take i)).length
            · have hltC : j < Zigolean.Theory.Source.countNZ (fun k => x.getD k 0) i := by
                rwa [hcount]
              rw [Zigolean.Theory.Source.nthNZ_lt _ i j hltC]
              have hR : (retained (x.take (i + 1))).get ⟨j, hj⟩ =
                  (retained (x.take i)).get ⟨j, hlt⟩ := by
                rw [List.get_of_eq hret]
                simp [List.get_eq_getElem, hlt]
              rw [hR]
              exact ih j hlt
            · have hjeq : j = (retained (x.take i)).length := by omega
              have hjcount : j = Zigolean.Theory.Source.countNZ (fun k => x.getD k 0) i := by
                rw [hcount]
                exact hjeq
              have hnth : Zigolean.Theory.Source.nthNZ (fun k => x.getD k 0) (i + 1) j =
                  (fun k => x.getD k 0) i := by
                rw [hjcount, Zigolean.Theory.Source.nthNZ_eq _ i hpos]
              rw [hnth]
              have hR : (retained (x.take (i + 1))).get ⟨j, hj⟩ = a := by
                rw [List.get_of_eq hret]
                simp only [List.get_eq_getElem]
                have hlenle : (retained (x.take i)).length ≤ j := by omega
                rw [List.getElem_append_right hlenle]
                have hsub : j - (retained (x.take i)).length = 0 := by omega
                simp [hsub]
              rw [hR]
              exact hfval

theorem nthNZ_eq_retained_get (x : List UInt8) (i j : Nat) (hi : i ≤ x.length)
    (hj : j < (SpecTransport.Pack.retained (x.take i)).length) :
    Zigolean.Theory.Source.nthNZ (fun k => x.getD k 0) i j =
      (SpecTransport.Pack.retained (x.take i)).get ⟨j, hj⟩ :=
  nthNZ_getD_eq_retained_get x i j hj

private theorem countNZ_congr (f g : Nat → UInt8) (i : Nat)
    (h : ∀ j, j < i → f j = g j) :
    Zigolean.Theory.Source.countNZ f i = Zigolean.Theory.Source.countNZ g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      have hfi : f i = g i := h i (Nat.lt_succ_self i)
      have hprev : Zigolean.Theory.Source.countNZ f i = Zigolean.Theory.Source.countNZ g i :=
        ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self i)))
      by_cases hz : f i = 0
      · have hgz : g i = 0 := by rw [← hfi]; exact hz
        rw [Zigolean.Theory.Source.countNZ_succ_zero f i hz,
          Zigolean.Theory.Source.countNZ_succ_zero g i hgz, hprev]
      · have hgz : g i ≠ 0 := by
          intro hg
          apply hz
          rw [hfi]
          exact hg
        rw [Zigolean.Theory.Source.countNZ_succ_pos f i hz,
          Zigolean.Theory.Source.countNZ_succ_pos g i hgz, hprev]

private theorem nthNZ_congr (f g : Nat → UInt8) :
    ∀ (i : Nat), (∀ j, j < i → f j = g j) → ∀ k,
      Zigolean.Theory.Source.nthNZ f i k = Zigolean.Theory.Source.nthNZ g i k := by
  intro i
  induction i with
  | zero => intro _ k; rfl
  | succ i ih =>
      intro h k
      have hfi : f i = g i := h i (Nat.lt_succ_self i)
      have hprev : ∀ j, j < i → f j = g j :=
        fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self i))
      have hc : Zigolean.Theory.Source.countNZ f i = Zigolean.Theory.Source.countNZ g i :=
        countNZ_congr f g i hprev
      have hrec : ∀ k, Zigolean.Theory.Source.nthNZ f i k =
          Zigolean.Theory.Source.nthNZ g i k := ih hprev
      simp only [Zigolean.Theory.Source.nthNZ, hfi, hc, hrec]

theorem packPost_ordered_prefix (x d : List UInt8)
    (srcId dstId : Zigolean.Core.AllocId) (f g : Nat → UInt8) (di : Nat → Bool)
    (base : Zigolean.Core.AllocId → Option Zigolean.Semantics.Model.Alloc)
    {v : Zigolean.Semantics.Exec.Value} {h : Zigolean.Semantics.Model.Heap}
    (hf : ∀ j, j < x.length → f j = x.getD j 0)
    (hpost : Zigolean.Theory.Source.PackPost srcId dstId x.length d.length f g di base v h) :
    v = .scalar (.usize (UInt64.ofNat (SpecTransport.Pack.retained x).length)) ∧
      ∀ (j : Nat) (hj : j < (SpecTransport.Pack.retained x).length),
        Zigolean.Semantics.Model.Heap.byte? h dstId j =
            some ((SpecTransport.Pack.retained x).get ⟨j, hj⟩) ∧
          Zigolean.Semantics.Model.Heap.initialized h dstId j = true := by
  obtain ⟨hv, hpref, _, _⟩ := hpost
  have hcount : Zigolean.Theory.Source.countNZ f x.length =
      (retained x).length := by
    rw [countNZ_congr f (fun j => x.getD j 0) x.length hf]
    simpa [retained] using countNZ_getD_eq_retained_length x x.length
  refine ⟨?_, ?_⟩
  · rw [hv, hcount]
  · intro j hj
    have hjcount : j < Zigolean.Theory.Source.countNZ f x.length := by rwa [hcount]
    obtain ⟨hbyte, hinit⟩ := hpref j hjcount
    have hget : Zigolean.Theory.Source.nthNZ f x.length j =
        (retained x).get ⟨j, hj⟩ := by
      rw [nthNZ_congr f (fun k => x.getD k 0) x.length hf j]
      have hj' : j < (retained (x.take x.length)).length := by
        simpa using hj
      have hn := nthNZ_eq_retained_get x x.length j (Nat.le_refl _) hj'
      rw [hn]
      simpa using List.get_of_eq (congrArg retained (List.take_length x)) ⟨j, hj'⟩
    refine ⟨?_, hinit⟩
    rw [hbyte, hget]

private theorem step_fixed_of_not_run (c : Zigolean.Semantics.Exec.Config)
    (h : ∀ s : Zigolean.Core.Stmt, c.ctrl ≠ .run s) :
    Zigolean.Semantics.Exec.step c = c := by
  obtain ⟨l, heap, ctrl, fs⟩ := c
  cases ctrl with
  | run s => exact absurd rfl (h s)
  | ret v => rfl
  | done => rfl
  | faulted f => rfl

private theorem iterate_fixed (n : Nat) {c : Zigolean.Semantics.Exec.Config}
    (h : ∀ s : Zigolean.Core.Stmt, c.ctrl ≠ .run s) :
    Zigolean.Semantics.Exec.iterate n c = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show Zigolean.Semantics.Exec.iterate n (Zigolean.Semantics.Exec.step c) = c
      rw [step_fixed_of_not_run c h]
      exact ih

private theorem iterate_step (n : Nat) (c : Zigolean.Semantics.Exec.Config) :
    Zigolean.Semantics.Exec.iterate n (Zigolean.Semantics.Exec.step c) =
      Zigolean.Semantics.Exec.step (Zigolean.Semantics.Exec.iterate n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
      exact ih (Zigolean.Semantics.Exec.step c)

private theorem iterate_add (a b : Nat) (c : Zigolean.Semantics.Exec.Config) :
    Zigolean.Semantics.Exec.iterate (a + b) c =
      Zigolean.Semantics.Exec.iterate b (Zigolean.Semantics.Exec.iterate a c) := by
  induction b generalizing a c with
  | zero => rfl
  | succ b ih =>
      rw [← Nat.add_assoc]
      show Zigolean.Semantics.Exec.iterate (a + b) (Zigolean.Semantics.Exec.step c) =
        Zigolean.Semantics.Exec.iterate b
          (Zigolean.Semantics.Exec.step (Zigolean.Semantics.Exec.iterate a c))
      rw [ih a (Zigolean.Semantics.Exec.step c), ← iterate_step a c]

private theorem iterate_branch_or_terminal
    {c : Zigolean.Semantics.Exec.Config} {v : Zigolean.Semantics.Exec.Value}
    {h : Zigolean.Semantics.Model.Heap}
    (ht : Zigolean.Theory.Source.TerminatesTo c v h) (n : Nat) :
    (∃ st : Zigolean.Core.Stmt,
        (Zigolean.Semantics.Exec.iterate n c).ctrl = .run st) ∨
      ∃ l' : Env,
        (Zigolean.Semantics.Exec.iterate n c).ctrl = .ret v ∧
          (Zigolean.Semantics.Exec.iterate n c).heap = h := by
  obtain ⟨n0, l0, hs0⟩ := ht
  have hi0 : Zigolean.Semantics.Exec.iterate n0 c =
      ⟨l0, h, .ret v, []⟩ :=
    Zigolean.Semantics.Exec.steps_sound hs0
  have hnotrun : ∀ s : Zigolean.Core.Stmt,
      (⟨l0, h, .ret v, []⟩ : Zigolean.Semantics.Exec.Config).ctrl ≠ .run s := by
    intro s hc
    cases hc
  by_cases hn : n ≤ n0
  · have hadd : n + (n0 - n) = n0 := Nat.add_sub_of_le hn
    have hiter : Zigolean.Semantics.Exec.iterate (n0 - n)
        (Zigolean.Semantics.Exec.iterate n c) = ⟨l0, h, .ret v, []⟩ := by
      rw [← iterate_add n (n0 - n) c, hadd, hi0]
    by_cases hrun : ∃ st : Zigolean.Core.Stmt,
        (Zigolean.Semantics.Exec.iterate n c).ctrl = .run st
    · exact Or.inl hrun
    · right
      have hnot : ∀ s : Zigolean.Core.Stmt,
          (Zigolean.Semantics.Exec.iterate n c).ctrl ≠ .run s := by
        intro s hs
        exact hrun ⟨s, hs⟩
      have hfix : Zigolean.Semantics.Exec.iterate (n0 - n)
          (Zigolean.Semantics.Exec.iterate n c) =
            Zigolean.Semantics.Exec.iterate n c := iterate_fixed _ hnot
      rw [hfix] at hiter
      exact ⟨l0, by rw [hiter], by rw [hiter]⟩
  · have hle : n0 ≤ n := by omega
    have hadd : n0 + (n - n0) = n := Nat.add_sub_of_le hle
    have hiter : Zigolean.Semantics.Exec.iterate n c = ⟨l0, h, .ret v, []⟩ := by
      have htmp : Zigolean.Semantics.Exec.iterate (n0 + (n - n0)) c =
          Zigolean.Semantics.Exec.iterate (n - n0)
            (Zigolean.Semantics.Exec.iterate n0 c) := iterate_add n0 (n - n0) c
      rw [← hadd, htmp, hi0]
      exact iterate_fixed _ hnotrun
    exact Or.inr ⟨l0, by rw [hiter], by rw [hiter]⟩

theorem zig_terminatesTo_allMaximal
    {c : Zigolean.Semantics.Exec.Config} {v : Zigolean.Semantics.Exec.Value}
    {h : Zigolean.Semantics.Model.Heap}
    (ht : Zigolean.Theory.Source.TerminatesTo c v h) :
    SpecTransport.Pack.ZigAllMaximalReturn c v h := by
  refine ⟨ht, ?_, ?_⟩
  · intro n c' hs
    have hiter : Zigolean.Semantics.Exec.iterate n c = c' :=
      Zigolean.Semantics.Exec.steps_sound hs
    rw [← hiter]
    exact iterate_branch_or_terminal ht n
  · intro n c' hs
    have hiter : Zigolean.Semantics.Exec.iterate n c = c' :=
      Zigolean.Semantics.Exec.steps_sound hs
    have hbr := iterate_branch_or_terminal ht n
    rw [hiter] at hbr
    rcases hbr with ⟨st, hctrl⟩ | ⟨l', hctrl, _⟩
    · rw [hctrl]
      constructor
      · intro h; cases h
      · intro fl h; cases h
    · rw [hctrl]
      constructor
      · intro h; cases h
      · intro fl h; cases h

private theorem retained_length_le_dst {p : PackInput} (hp : PackDomain p) :
    (retained p.1).length ≤ p.2.length := by
  have hle : (retained p.1).length ≤ p.1.length :=
    List.length_filter_le (fun b : UInt8 => b != 0) p.1
  have hcap : p.1.length ≤ p.2.length := hp.1
  omega

private theorem packF_count_lt {p : PackInput} (hp : PackDomain p) :
    (packF p).1 < 2 ^ 64 := by
  have hle : (packF p).1 ≤ p.1.length := by
    change (retained p.1).length ≤ p.1.length
    exact List.length_filter_le (fun b : UInt8 => b != 0) p.1
  have hsrc64 : p.1.length < 2 ^ 64 := hp.2.1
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

private theorem countNZ_bytesOf_eq_retained_length (x : List UInt8) :
    Zigolean.Theory.Source.countNZ (bytesOf x) x.length =
      (retained x).length := by
  change Zigolean.Theory.Source.countNZ (fun j => x.getD j 0) x.length =
    (retained x).length
  have h := countNZ_eq_retained_length x x.length (Nat.le_refl _)
  rw [List.take_length] at h
  exact h

private theorem nthNZ_bytesOf_eq_retained_get (x : List UInt8) {j : Nat}
    (hj : j < (retained x).length) :
    Zigolean.Theory.Source.nthNZ (bytesOf x) x.length j =
      (retained x).get ⟨j, hj⟩ := by
  have hjTake : j < (retained (x.take x.length)).length := by simpa using hj
  have h1 : Zigolean.Theory.Source.nthNZ (fun k => x.getD k 0) x.length j =
      (retained (x.take x.length)).get ⟨j, hjTake⟩ :=
    nthNZ_eq_retained_get x x.length j (Nat.le_refl _) hjTake
  rw [show bytesOf x = (fun k => x.getD k 0) from rfl, h1]
  simp

private theorem heapByte_srcAlloc {h : Heap} {id len : Nat} {f : Nat → UInt8}
    (hlook : h.lookup id = some (srcAlloc len f)) {j : Nat} (hj : j < len) :
    Heap.byte? h id j = some (f j) := by
  simp [Heap.byte?, hlook, srcAlloc, Alloc.inBounds, hj]

theorem zigNeutralDecode_iff_pack {p : PackInput} {s : ZigState} {o : ZigOutcome}
    {y : PackOutcome} (hp : PackDomain p) (hrep : zigRepresent p s) :
    zigPackDecode p s o y ↔ zigNeutralDecode p s o y ∧ y = packF p := by
  constructor
  · intro hpack
    unfold zigPackDecode at hpack
    rcases hpack with ⟨hy, srcId, dstId, base, hs1, hs2, hret, hpref, hsuf,
      hsrc, hframe⟩
    obtain ⟨rSrc, rDst, rBase, hrne, rhs1, rhs2⟩ := hrep
    have he : kernelEnv (srcDesc srcId p.1.length) (dstDesc dstId p.2.length) =
        kernelEnv (srcDesc rSrc p.1.length) (dstDesc rDst p.2.length) :=
      hs1.symm.trans rhs1
    have hne : srcId ≠ dstId := by
      have hsid : srcId = rSrc := kernelEnv_src_eq he
      have hdid : dstId = rDst := kernelEnv_dst_eq he
      rwa [hsid, hdid]
    subst y
    refine ⟨⟨srcId, dstId, base, hne, hs1, hs2, packF_count_lt hp,
      by simpa [packF] using hret, rfl, packF_dst_length hp, ?_, ?_, ?_,
      hframe⟩, rfl⟩
    · intro j hj
      simpa [packF] using hsrc j hj
    · intro j hjd
      by_cases hjlt : j < (retained p.1).length
      · rw [packF_dst_getD_lt hjlt]
        exact (hpref j hjlt).1
      · have hjge : (retained p.1).length ≤ j := Nat.le_of_not_gt hjlt
        rw [packF_dst_getD_ge hjge hjd]
        exact (hsuf j hjge hjd).1
    · intro j hjd
      by_cases hjlt : j < (retained p.1).length
      · exact (hpref j hjlt).2
      · exact (hsuf j (Nat.le_of_not_gt hjlt) hjd).2
  · intro h
    obtain ⟨hN, hy⟩ := h
    subst y
    obtain ⟨srcId, dstId, base, hne, hs1, hs2, hylt, ho, hlen1, hlen2,
      hsrc, hdst, hinit, hframe⟩ := hN
    unfold zigPackDecode
    refine ⟨rfl, srcId, dstId, base, hs1, hs2, ?_, ?_, ?_, ?_, hframe⟩
    · simpa [packF] using ho
    · intro j hj
      have hjd : j < p.2.length := by
        have hk := retained_length_le_dst hp
        omega
      constructor
      · rw [hdst j hjd, packF_dst_getD_lt hj]
      · exact hinit j hjd
    · intro j hj hjd
      have hjge : (retained p.1).length ≤ j := hj
      constructor
      · rw [hdst j hjd, packF_dst_getD_ge hjge hjd]
      · exact hinit j hjd
    · intro j hj
      simpa [packF] using hsrc j hj

theorem zig_neutral_observation_eq_packF {p : PackInput} {s : ZigState}
    {o : ZigOutcome} {y : PackOutcome} {srcId dstId : AllocId}
    {base : AllocId → Option Alloc}
    (hs1 : s.1 = kernelEnv (srcDesc srcId p.1.length) (dstDesc dstId p.2.length))
    (hN : zigNeutralDecode p s o y)
    (hpost : Zigolean.Theory.Source.PackPost srcId dstId p.1.length p.2.length
      (bytesOf p.1) (bytesOf p.2) (fun _ => true) base o.1 o.2)
    (hp : PackDomain p) : y = packF p := by
  obtain ⟨srcId', dstId', base', hne', hs1', hs2', hylt, ho, hlen1, hlen2,
    hsrc, hdst, hinit, hframe⟩ := hN
  have he : kernelEnv (srcDesc srcId' p.1.length) (dstDesc dstId' p.2.length) =
      kernelEnv (srcDesc srcId p.1.length) (dstDesc dstId p.2.length) :=
    hs1'.symm.trans hs1
  have hsid : srcId' = srcId := kernelEnv_src_eq he
  have hdid : dstId' = dstId := kernelEnv_dst_eq he
  subst srcId'
  subst dstId'
  obtain ⟨hpost_v, hpost_pref, hpost_suff, hpost_src⟩ := hpost
  have hcount_eq : Zigolean.Theory.Source.countNZ (bytesOf p.1) p.1.length =
      (retained p.1).length := countNZ_bytesOf_eq_retained_length p.1
  have hy1 : y.1 = (retained p.1).length := by
    have hval : o.1 =
        .scalar (.usize (UInt64.ofNat (retained p.1).length)) := by
      rw [hpost_v, hcount_eq]
    have hscalar : Zigolean.Semantics.Exec.Value.scalar
          (.usize (UInt64.ofNat y.1)) =
        Zigolean.Semantics.Exec.Value.scalar
          (.usize (UInt64.ofNat (retained p.1).length)) :=
      ho.symm.trans hval
    injection hscalar with hcore
    injection hcore with hU
    have hreslt : (retained p.1).length < 2 ^ 64 := by
      have hle : (retained p.1).length ≤ p.1.length := List.length_filter_le
        (fun b : UInt8 => b != 0) p.1
      have hsrc64 : p.1.length < 2 ^ 64 := hp.2.1
      omega
    exact uint64_ofNat_injective hylt hreslt hU
  have hsrcByte : ∀ j, j < p.1.length →
      Heap.byte? o.2 srcId j = some (p.1.getD j 0) := by
    intro j hj
    have h := heapByte_srcAlloc (h := o.2) (id := srcId) (len := p.1.length)
      (f := bytesOf p.1) hpost_src hj
    simpa [bytesOf] using h
  have hy_src : y.2.1 = p.1 := by
    apply list_eq_of_getD_zero hlen1
    intro j hj
    have hj' : j < p.1.length := by rwa [hlen1] at hj
    have hb : some (y.2.1.getD j 0) = some (p.1.getD j 0) :=
      (hsrc j hj').symm.trans (hsrcByte j hj')
    exact Option.some.inj hb
  have hy_dst_getD : ∀ j, j < p.2.length →
      y.2.2.getD j 0 = (packF p).2.2.getD j 0 := by
    intro j hjd
    by_cases hjlt : j < (retained p.1).length
    · have hpre := hpost_pref j (by rw [hcount_eq]; exact hjlt)
      have hb := hdst j hjd
      have hsome : some (y.2.2.getD j 0) =
          some (Zigolean.Theory.Source.nthNZ (bytesOf p.1) p.1.length j) :=
        hb.symm.trans hpre.1
      have hval : y.2.2.getD j 0 =
          Zigolean.Theory.Source.nthNZ (bytesOf p.1) p.1.length j :=
        Option.some.inj hsome
      rw [hval, nthNZ_bytesOf_eq_retained_get p.1 hjlt,
        packF_dst_getD_lt hjlt]
    · have hjge : (retained p.1).length ≤ j := Nat.le_of_not_gt hjlt
      have hsuff := hpost_suff j (by rw [hcount_eq]; exact hjge) hjd
      have hb := hdst j hjd
      have hsome : some (y.2.2.getD j 0) = some (bytesOf p.2 j) :=
        hb.symm.trans hsuff.1
      have hval : y.2.2.getD j 0 = p.2.getD j 0 := by
        have hv := Option.some.inj hsome
        simpa [bytesOf] using hv
      rw [hval, packF_dst_getD_ge hjge hjd]
  have hy_dst : y.2.2 = (packF p).2.2 := by
    apply list_eq_of_getD_zero
    · exact hlen2.trans (packF_dst_length hp).symm
    · intro j hj
      have hj' : j < p.2.length := by rwa [hlen2] at hj
      exact hy_dst_getD j hj'
  have hy1_pack : y.1 = (packF p).1 := by
    simpa [packF] using hy1
  have hy_src_pack : y.2.1 = (packF p).2.1 := by
    simpa [packF] using hy_src
  exact Prod.ext hy1_pack (Prod.ext hy_src_pack hy_dst)

theorem zigPack_returnsOfTotal : ReturnsOfTotal SpecTransport.Pack.zigPackModel := by
  intro m s hsafe
  obtain ⟨v, h, hmax⟩ := hsafe
  exact ⟨(v, h), hmax.1⟩

theorem zigPack_covers :
    SpecTransport.Pack.zigPackModel.Covers SpecTransport.Pack.packSpec := by
  intro p hp
  refine ⟨(kernelEnv (srcDesc 0 p.1.length) (dstDesc 1 p.2.length),
    heapAt 0 1 p.1.length p.2.length (bytesOf p.1) (bytesOf p.2)
      (fun _ => true) 0 0 (fun _ => none)), ?_⟩
  exact ⟨0, 1, fun _ => none, by decide, rfl, rfl⟩

private theorem terminatesTo_unique
    {c : Zigolean.Semantics.Exec.Config}
    {v₁ v₂ : Zigolean.Semantics.Exec.Value}
    {h₁ h₂ : Zigolean.Semantics.Model.Heap}
    (h1 : Zigolean.Theory.Source.TerminatesTo c v₁ h₁)
    (h2 : Zigolean.Theory.Source.TerminatesTo c v₂ h₂) :
    v₁ = v₂ ∧ h₁ = h₂ := by
  obtain ⟨n1, l1, hs1⟩ := h1
  obtain ⟨n2, l2, hs2⟩ := h2
  have hi1 : Zigolean.Semantics.Exec.iterate n1 c =
      ⟨l1, h₁, .ret v₁, []⟩ :=
    Zigolean.Semantics.Exec.steps_sound hs1
  have hi2 : Zigolean.Semantics.Exec.iterate n2 c =
      ⟨l2, h₂, .ret v₂, []⟩ :=
    Zigolean.Semantics.Exec.steps_sound hs2
  have hterm : ∀ (l : Env)
      (v : Zigolean.Semantics.Exec.Value)
      (h : Zigolean.Semantics.Model.Heap),
      ∀ s : Zigolean.Core.Stmt,
        (⟨l, h, .ret v, []⟩ : Zigolean.Semantics.Exec.Config).ctrl ≠ .run s := by
    intro l v h s hc
    cases hc
  have cfg_eq : (⟨l1, h₁, .ret v₁, []⟩ : Zigolean.Semantics.Exec.Config) =
      ⟨l2, h₂, .ret v₂, []⟩ := by
    by_cases hle : n1 ≤ n2
    · have hia : Zigolean.Semantics.Exec.iterate n2 c =
          ⟨l1, h₁, .ret v₁, []⟩ := by
        calc
          Zigolean.Semantics.Exec.iterate n2 c =
              Zigolean.Semantics.Exec.iterate (n1 + (n2 - n1)) c := by
            rw [Nat.add_sub_of_le hle]
          _ = Zigolean.Semantics.Exec.iterate (n2 - n1)
                (Zigolean.Semantics.Exec.iterate n1 c) :=
            iterate_add n1 (n2 - n1) c
          _ = Zigolean.Semantics.Exec.iterate (n2 - n1)
                ⟨l1, h₁, .ret v₁, []⟩ := by rw [hi1]
          _ = ⟨l1, h₁, .ret v₁, []⟩ := iterate_fixed _ (hterm l1 v₁ h₁)
      rw [hi2] at hia
      exact hia.symm
    · have hle' : n2 ≤ n1 := by omega
      have hia : Zigolean.Semantics.Exec.iterate n1 c =
          ⟨l2, h₂, .ret v₂, []⟩ := by
        calc
          Zigolean.Semantics.Exec.iterate n1 c =
              Zigolean.Semantics.Exec.iterate (n2 + (n1 - n2)) c := by
            rw [Nat.add_sub_of_le hle']
          _ = Zigolean.Semantics.Exec.iterate (n1 - n2)
                (Zigolean.Semantics.Exec.iterate n2 c) :=
            iterate_add n2 (n1 - n2) c
          _ = Zigolean.Semantics.Exec.iterate (n1 - n2)
                ⟨l2, h₂, .ret v₂, []⟩ := by rw [hi2]
          _ = ⟨l2, h₂, .ret v₂, []⟩ := iterate_fixed _ (hterm l2 v₂ h₂)
      rw [hi1] at hia
      exact hia
  cases cfg_eq
  exact ⟨rfl, rfl⟩

private theorem packNonzero_done
    (srcId dstId srcLen dstLen : Nat) (f g : Nat → UInt8) (di : Nat → Bool)
    (base : AllocId → Option Alloc)
    (hpre : PackPre srcId dstId srcLen dstLen) :
    ∃ v h, TerminatesTo
        ⟨kernelEnv (srcDesc srcId srcLen) (dstDesc dstId dstLen),
         heapAt srcId dstId srcLen dstLen f g di 0 0 base,
         .run packNonzeroBody, []⟩ v h ∧
      v = .scalar (.usize (UInt64.ofNat (countNZ f srcLen))) ∧
      h = heapAt srcId dstId srcLen dstLen f g di srcLen (countNZ f srcLen) base := by
  have hne : srcId ≠ dstId := hpre.distinct
  have hcap : srcLen ≤ dstLen := hpre.capacity
  have hsrc64 : srcLen < 2 ^ 64 := hpre.srcLenLt
  have hdst64 : dstLen < 2 ^ 64 := hpre.dstLenLt
  let E := srcDesc srcId srcLen
  let D := dstDesc dstId dstLen
  let h0 := heapAt srcId dstId srcLen dstLen f g di 0 0 base
  let F : List Frame := [Frame.seq restStmt, Frame.decl 3, Frame.decl 2, Frame.block]
  have s1 : Step ⟨kernelEnv E D, h0, .run packNonzeroBody, []⟩
      ⟨kernelEnv E D, h0,
        .run (.decl (S 55 72) .var 2 .usize (.usizeLit (S 70 71) 0)
          (.decl (S 77 94) .var 3 .usize (.usizeLit (S 92 93) 0)
            (.seq (S 99 266) whileStmt restStmt))), [Frame.block]⟩ := by
    simpa [packNonzeroBody, stepBlock] using
      (Step.block (kernelEnv E D) h0 [] (S 49 266)
        (.decl (S 55 72) .var 2 .usize (.usizeLit (S 70 71) 0)
          (.decl (S 77 94) .var 3 .usize (.usizeLit (S 92 93) 0)
            (.seq (S 99 266) whileStmt restStmt))))
  have s2 : Step ⟨kernelEnv E D, h0,
        .run (.decl (S 55 72) .var 2 .usize (.usizeLit (S 70 71) 0)
          (.decl (S 77 94) .var 3 .usize (.usizeLit (S 92 93) 0)
            (.seq (S 99 266) whileStmt restStmt))), [Frame.block]⟩
      ⟨⟨2, .scalar (.usize 0), .var⟩ :: kernelEnv E D, h0,
        .run (.decl (S 77 94) .var 3 .usize (.usizeLit (S 92 93) 0)
          (.seq (S 99 266) whileStmt restStmt)), [Frame.decl 2, Frame.block]⟩ := by
    have h := Step.decl (kernelEnv E D) h0 [Frame.block] (S 55 72) .var 2 .usize
      (.usizeLit (S 70 71) 0)
      (.decl (S 77 94) .var 3 .usize (.usizeLit (S 92 93) 0)
        (.seq (S 99 266) whileStmt restStmt))
    simp only [stepDecl, eval] at h
    simpa using h
  have s3 : Step ⟨⟨2, .scalar (.usize 0), .var⟩ :: kernelEnv E D, h0,
        .run (.decl (S 77 94) .var 3 .usize (.usizeLit (S 92 93) 0)
          (.seq (S 99 266) whileStmt restStmt)), [Frame.decl 2, Frame.block]⟩
      ⟨⟨3, .scalar (.usize 0), .var⟩ :: ⟨2, .scalar (.usize 0), .var⟩ :: kernelEnv E D,
        h0, .run (.seq (S 99 266) whileStmt restStmt),
        [Frame.decl 3, Frame.decl 2, Frame.block]⟩ := by
    have h := Step.decl (⟨2, .scalar (.usize 0), .var⟩ :: kernelEnv E D) h0
      [Frame.decl 2, Frame.block] (S 77 94) .var 3 .usize (.usizeLit (S 92 93) 0)
      (.seq (S 99 266) whileStmt restStmt)
    simp only [stepDecl, eval] at h
    simpa using h
  have he : env 0 0 (srcDesc srcId srcLen) (dstDesc dstId dstLen)
      = ⟨3, .scalar (.usize 0), .var⟩ :: ⟨2, .scalar (.usize 0), .var⟩
          :: kernelEnv (srcDesc srcId srcLen) (dstDesc dstId dstLen) := by
    simp [env, kernelEnv]
  have s4 : Step ⟨⟨3, .scalar (.usize 0), .var⟩ :: ⟨2, .scalar (.usize 0), .var⟩
        :: kernelEnv E D, h0, .run (.seq (S 99 266) whileStmt restStmt),
        [Frame.decl 3, Frame.decl 2, Frame.block]⟩
      ⟨⟨3, .scalar (.usize 0), .var⟩ :: ⟨2, .scalar (.usize 0), .var⟩ :: kernelEnv E D,
        h0, .run whileStmt, F⟩ := by
    simpa [stepSeq, F] using
      (Step.seq (⟨3, .scalar (.usize 0), .var⟩ :: ⟨2, .scalar (.usize 0), .var⟩
          :: kernelEnv E D) h0 [Frame.decl 3, Frame.decl 2, Frame.block]
        (S 99 266) whileStmt restStmt)
  have hA : Steps 4 ⟨kernelEnv E D, h0, .run packNonzeroBody, []⟩
      ⟨env 0 0 E D, h0, .run whileStmt, F⟩ := by
    have h4 := Steps.succ s1 (Steps.succ s2 (Steps.succ s3 (Steps.succ s4 (Steps.zero _))))
    simpa [he, E, D, F] using h4
  have hinv0 : PackInv srcId dstId srcLen dstLen f g di base srcLen
      (env 0 0 E D) h0 := by
    refine ⟨0, 0, by omega, by simp [countNZ], by omega, rfl, rfl, by omega⟩
  obtain ⟨KL, l', h', hstepsL, hdone⟩ :=
    while_rule (sp := S 99 250) (cond := condExpr) (body := loopBody) (F := F)
      (inv := PackInv srcId dstId srcLen dstLen f g di base)
      (done := PackDone srcId dstId srcLen dstLen f g di base)
      (by
        intro n l h hinv
        obtain ⟨i, k, hile, hk, hklen, hl, hh, hn⟩ := hinv
        have hi64 : i < 2 ^ 64 := by omega
        refine ⟨decide (i < srcLen), ?_⟩
        rw [hl, hh]
        exact eval_cond k i (srcDesc srcId srcLen) (dstDesc dstId dstLen)
          (heapAt srcId dstId srcLen dstLen f g di i k base) hi64 hsrc64)
      (by
        intro n l h hinv hfalse
        obtain ⟨i, k, hile, hk, hklen, hl, hh, hn⟩ := hinv
        have hi64 : i < 2 ^ 64 := by omega
        rw [hl, hh] at hfalse
        rw [eval_cond k i (srcDesc srcId srcLen) (dstDesc dstId dstLen)
          (heapAt srcId dstId srcLen dstLen f g di i k base) hi64 hsrc64] at hfalse
        have hlen : (srcDesc srcId srcLen).length = srcLen := rfl
        have hd : decide (i < srcLen) = false := by
          simpa only [Except.ok.injEq, Zigolean.Semantics.Exec.Value.scalar.injEq,
            Zigolean.Core.Value.bool.injEq, hlen] using hfalse
        have hge : ¬ i < srcLen := of_decide_eq_false hd
        have hieq : i = srcLen := by omega
        refine ⟨k, ?_, hklen, ?_, ?_⟩
        · rw [hk, hieq]
        · rw [hl, hieq]
        · rw [hh, hieq])
      (by
        intro n l h hinv htrue
        obtain ⟨i, k, hile, hk, hklen, hl, hh, hn⟩ := hinv
        have hi64 : i < 2 ^ 64 := by omega
        rw [hl, hh] at htrue
        rw [eval_cond k i (srcDesc srcId srcLen) (dstDesc dstId dstLen)
          (heapAt srcId dstId srcLen dstLen f g di i k base) hi64 hsrc64] at htrue
        have hlen : (srcDesc srcId srcLen).length = srcLen := rfl
        have hd : decide (i < srcLen) = true := by
          simpa only [Except.ok.injEq, Zigolean.Semantics.Exec.Value.scalar.injEq,
            Zigolean.Core.Value.bool.injEq, hlen] using htrue
        have hiLt : i < srcLen := of_decide_eq_true hd
        have hk_le_i : k ≤ i := by rw [hk]; exact countNZ_le f i
        have hk_dst : k < dstLen := by omega
        have hm : srcLen - (i + 1) < n := by omega
        by_cases hb : f i = 0
        · obtain ⟨K, hsteps⟩ :=
            bodyRun_zero srcId dstId srcLen dstLen i k f g di base F
              hne hiLt hi64 hsrc64 hdst64 hb
          refine ⟨srcLen - (i + 1), hm, K,
            env k (i + 1) (srcDesc srcId srcLen) (dstDesc dstId dstLen),
            heapAt srcId dstId srcLen dstLen f g di (i + 1) k base, ?_, ?_⟩
          · rw [hl, hh, heapAt_zero srcId dstId srcLen dstLen f g di i k base hb]
            exact hsteps
          · refine ⟨i + 1, k, by omega, ?_, hklen, rfl, rfl, rfl⟩
            rw [countNZ_succ_zero f i hb]
            exact hk
        · obtain ⟨K, hsteps⟩ :=
            bodyRun_nonzero srcId dstId srcLen dstLen i k f g di base F
              hne hk hk_dst hiLt hi64 hsrc64 hdst64 hb
          refine ⟨srcLen - (i + 1), hm, K,
            env (k + 1) (i + 1) (srcDesc srcId srcLen) (dstDesc dstId dstLen),
            heapAt srcId dstId srcLen dstLen f g di (i + 1) (k + 1) base, ?_, ?_⟩
          · rw [hl, hh,
              ← heapAt_setByte srcId dstId srcLen dstLen f g di i k base hne hk hb]
            exact hsteps
          · refine ⟨i + 1, k + 1, by omega, ?_, by omega, rfl, rfl, rfl⟩
            rw [countNZ_succ_pos f i hb, hk])
      srcLen (env 0 0 E D) h0 hinv0
  obtain ⟨kk, hk', hklen', hl', hh'⟩ := hdone
  have hF : finish l' h' F
      = ⟨l', h', .run restStmt, [Frame.decl 3, Frame.decl 2, Frame.block]⟩ := by
    simp [F, finish_seq]
  have s5 : Step (finish l' h' F)
      ⟨l', h', .run (.ret (S 255 264) (.local (S 262 263) 3 .usize)),
        [Frame.seq (.skip (S 49 266)), Frame.decl 3, Frame.decl 2, Frame.block]⟩ := by
    rw [hF]
    simpa [restStmt, stepSeq] using
      (Step.seq l' h' [Frame.decl 3, Frame.decl 2, Frame.block] (S 255 266)
        (.ret (S 255 264) (.local (S 262 263) 3 .usize)) (.skip (S 49 266)))
  have hlook3 : eval l' h' (.local (S 262 263) 3 .usize)
      = .ok (.scalar (.usize (UInt64.ofNat kk))) := by
    rw [hl']
    simp [eval, env, Env.lookup]
  have s6 : Step ⟨l', h', .run (.ret (S 255 264) (.local (S 262 263) 3 .usize)),
        [Frame.seq (.skip (S 49 266)), Frame.decl 3, Frame.decl 2, Frame.block]⟩
      ⟨l', h', .ret (.scalar (.usize (UInt64.ofNat kk))), []⟩ := by
    have h := Step.ret l' h'
      [Frame.seq (.skip (S 49 266)), Frame.decl 3, Frame.decl 2, Frame.block]
      (S 255 264) (.local (S 262 263) 3 .usize)
    simp only [stepRet, hlook3] at h
    exact h
  have hC : Steps 2 (finish l' h' F)
      ⟨l', h', .ret (.scalar (.usize (UInt64.ofNat kk))), []⟩ :=
    Steps.succ s5 (Steps.succ s6 (Steps.zero _))
  have hAll : Steps ((4 + KL) + 2) ⟨kernelEnv E D, h0, .run packNonzeroBody, []⟩
      ⟨l', h', .ret (.scalar (.usize (UInt64.ofNat kk))), []⟩ :=
    steps_trans (steps_trans hA hstepsL) hC
  refine ⟨.scalar (.usize (UInt64.ofNat kk)), h',
    ⟨(4 + KL) + 2, l', ?_⟩, ?_, ?_⟩
  · simpa [E, D, h0] using hAll
  · rw [hk']
  · simpa [hk'] using hh'

theorem zig_control_realises :
    SpecTransport.Pack.zigPackModel.Realises SpecTransport.Pack.packSpec
      Zigolean.Theory.Source.packNonzeroCore := by
  intro p s hp hrep
  obtain ⟨srcId, dstId, base, hne, hs1, hs2⟩ := hrep
  have hcap : p.1.length ≤ p.2.length := hp.1
  have hsrc64 : p.1.length < 2 ^ 64 := hp.2.1
  have hdst64 : p.2.length < 2 ^ 64 := hp.2.2.1
  obtain ⟨v, hfin, ht, hv, hh⟩ :=
    packNonzero_done srcId dstId p.1.length p.2.length
      (bytesOf p.1) (bytesOf p.2) (fun _ => true) base
      ⟨hne, hcap, hsrc64, hdst64⟩
  have hconf : zigConfig packNonzeroCore s.1 s.2 =
      ⟨kernelEnv (srcDesc srcId p.1.length) (dstDesc dstId p.2.length),
       heapAt srcId dstId p.1.length p.2.length
         (bytesOf p.1) (bytesOf p.2) (fun _ => true) 0 0 base,
       .run packNonzeroBody, []⟩ := by
    simp [zigConfig, hs1, hs2, Zigolean.Theory.Source.packNonzeroCore]
  have ht' : TerminatesTo (zigConfig packNonzeroCore s.1 s.2) v hfin := by
    rwa [hconf]
  refine ⟨⟨v, hfin, zig_terminatesTo_allMaximal ht'⟩, ?_⟩
  intro o ho
  have hov : o.1 = v := (terminatesTo_unique ho ht').1
  have hoh : o.2 = hfin := (terminatesTo_unique ho ht').2
  have hlen : countNZ (bytesOf p.1) p.1.length = (retained p.1).length := by
    have h := countNZ_eq_retained_length p.1 p.1.length (Nat.le_refl _)
    rw [List.take_length] at h
    exact h
  have hfinal : hfin =
      heapAt srcId dstId p.1.length p.2.length (bytesOf p.1) (bytesOf p.2)
        (fun _ => true) p.1.length (retained p.1).length base := by
    rw [hh, hlen]
  have hk_le : (retained p.1).length ≤ p.2.length := by
    have hle : (retained p.1).length ≤ p.1.length :=
      List.length_filter_le (fun b : UInt8 => b != 0) p.1
    omega
  have hret : o.1 = .scalar (.usize (UInt64.ofNat (retained p.1).length)) := by
    rw [hov, hv, hlen]
  have hprefix : ∀ (j : Nat) (hj : j < (retained p.1).length),
      Zigolean.Semantics.Model.Heap.byte? o.2 dstId j =
          some ((retained p.1).get ⟨j, hj⟩) ∧
        Zigolean.Semantics.Model.Heap.initialized o.2 dstId j = true := by
    intro j hj
    constructor
    · rw [hoh, hfinal]
      have hbyte := Zigolean.Theory.Source.heapAt_byte_dst_lt
        srcId dstId p.1.length p.2.length
        (bytesOf p.1) (bytesOf p.2) (fun _ => true)
        p.1.length (retained p.1).length base (Ne.symm hne) hk_le hj
      rw [hbyte]
      congr 1
      have hjTake : j < (retained (p.1.take p.1.length)).length := by
        simpa using hj
      have hc5' : Zigolean.Theory.Source.nthNZ (bytesOf p.1) p.1.length j =
          (retained (p.1.take p.1.length)).get ⟨j, hjTake⟩ :=
        nthNZ_eq_retained_get p.1 p.1.length j (Nat.le_refl _) hjTake
      rw [hc5']
      simpa using List.get_of_eq (congrArg retained (List.take_length p.1))
        ⟨j, hjTake⟩
    · rw [hoh, hfinal]
      exact Zigolean.Theory.Source.heapAt_init_dst_lt
        srcId dstId p.1.length p.2.length
        (bytesOf p.1) (bytesOf p.2) (fun _ => true)
        p.1.length (retained p.1).length base (Ne.symm hne) hk_le hj
  have hsuffix : ∀ j, (retained p.1).length ≤ j → j < p.2.length →
      Zigolean.Semantics.Model.Heap.byte? o.2 dstId j =
          some (p.2.getD j 0) ∧
        Zigolean.Semantics.Model.Heap.initialized o.2 dstId j = true := by
    intro j hj hjd
    constructor
    · rw [hoh, hfinal]
      have hbyte := Zigolean.Theory.Source.heapAt_byte_dst_ge
        srcId dstId p.1.length p.2.length
        (bytesOf p.1) (bytesOf p.2) (fun _ => true)
        p.1.length (retained p.1).length base (Ne.symm hne) hj hjd
      rw [hbyte]
      simp [bytesOf]
    · rw [hoh, hfinal]
      have hinit := Zigolean.Theory.Source.heapAt_init_dst_ge
        srcId dstId p.1.length p.2.length
        (bytesOf p.1) (bytesOf p.2) (fun _ => true)
        p.1.length (retained p.1).length base (Ne.symm hne) hj hjd
      simpa using hinit
  have hsource : ∀ j, j < p.1.length →
      Zigolean.Semantics.Model.Heap.byte? o.2 srcId j = some (p.1.getD j 0) := by
    intro j hj
    rw [hoh, hfinal]
    simp [Zigolean.Semantics.Model.Heap.byte?, Zigolean.Semantics.Model.Heap.lookup,
      Zigolean.Theory.Source.heapAt, Zigolean.Theory.Source.srcAlloc,
      Zigolean.Semantics.Model.Alloc.inBounds, hj, bytesOf]
  have hframe : ∀ id, id ≠ srcId → id ≠ dstId →
      o.2.lookup id = s.2.lookup id := by
    intro id his hid
    have h1 := Zigolean.Theory.Source.heapAt_lookup_other
      srcId dstId p.1.length p.2.length
      (bytesOf p.1) (bytesOf p.2) (fun _ => true)
      p.1.length (retained p.1).length base his hid
    have h2 := Zigolean.Theory.Source.heapAt_lookup_other
      srcId dstId p.1.length p.2.length
      (bytesOf p.1) (bytesOf p.2) (fun _ => true) 0 0 base his hid
    rw [hoh, hfinal, hs2, h1, h2]
  have hpack : zigPackDecode p s o (packF p) := by
    unfold zigPackDecode
    exact ⟨rfl, srcId, dstId, base, hs1, hs2, hret, hprefix, hsuffix, hsource, hframe⟩
  have hN := (zigNeutralDecode_iff_pack (p := p) (s := s) (o := o) (y := packF p)
    hp ⟨srcId, dstId, base, hne, hs1, hs2⟩).1 hpack
  exact hN.1

end SpecTransport.Pack
