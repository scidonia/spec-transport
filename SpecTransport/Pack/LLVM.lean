/-
The LeanLLVM adapter for `packSpec`: state and outcome views, argument
representation, the neutral decoder, the total-safety/return predicates, the
language model, the coverage state, and the no-copy program.
-/

import SpecTransport.Core.Interface
import SpecTransport.Pack.Spec
import SpecTransport.Core.Correspondence
import LeanLLVM.Semantics
import LeanLLVM.Refinement.Relation

namespace SpecTransport.Pack

open LeanLLVM
open LeanLLVM.Refinement

abbrev LLVMState := List Value × Mem × Nat
abbrev LLVMOutcome := Option Value × Mem

def llvmArgs (baseSrc baseDst n m : Nat) : List Value :=
  [.ptr baseSrc, .int 64 (BitVec.ofNat 64 n),
   .ptr baseDst, .int 64 (BitVec.ofNat 64 m)]

def llvmRepresent (p : PackInput) (s : LLVMState) : Prop :=
  ∃ baseSrc baseDst : Nat,
    baseSrc ≠ baseDst ∧
    (∀ i j, i < p.1.length → j < p.2.length → baseSrc + i ≠ baseDst + j) ∧
    s.1 = llvmArgs baseSrc baseDst p.1.length p.2.length ∧
    readBytes s.2.1 baseSrc p.1.length = some p.1 ∧
    readBytes s.2.1 baseDst p.2.length = some p.2

def llvmNeutralDecode (p : PackInput) (s : LLVMState) (o : LLVMOutcome)
    (y : PackOutcome) : Prop :=
  ∃ baseSrc baseDst : Nat,
    baseSrc ≠ baseDst ∧
    (∀ i j, i < p.1.length → j < p.2.length → baseSrc + i ≠ baseDst + j) ∧
    s.1 = llvmArgs baseSrc baseDst p.1.length p.2.length ∧
    readBytes s.2.1 baseSrc p.1.length = some p.1 ∧
    readBytes s.2.1 baseDst p.2.length = some p.2 ∧
    y.1 < 2 ^ 64 ∧
    o.1 = some (.int 64 (BitVec.ofNat 64 y.1)) ∧
    y.2.1.length = p.1.length ∧
    y.2.2.length = p.2.length ∧
    readBytes o.2 baseSrc p.1.length = some y.2.1 ∧
    readBytes o.2 baseDst p.2.length = some y.2.2 ∧
    ∀ a, (∀ j, j < p.2.length → a ≠ baseDst + j) →
      readByte o.2 a = readByte s.2.1 a

def llvmEntry (m : Function) (s : LLVMState) : State :=
  EntryState m s.1 s.2.1 s.2.2

def llvmReturns (m : Function) (s : LLVMState) (o : LLVMOutcome) : Prop :=
  ∃ n : Nat, runFuel noCalls n m (llvmEntry m s) = some (.ret o.1 o.2)

def llvmTotalSafe (m : Function) (s : LLVMState) : Prop :=
  (∃ n v m', runFuel noCalls n m (llvmEntry m s) = some (.ret (some v) m')) ∧
  ∀ n o, runFuel noCalls n m (llvmEntry m s) = some o →
    ∃ v m', o = .ret (some v) m'

theorem llvmNeutralDecode_unique {p : PackInput} {s : LLVMState} {o : LLVMOutcome}
    {y y' : PackOutcome} (h1 : llvmNeutralDecode p s o y)
    (h2 : llvmNeutralDecode p s o y') : y = y' := by
  obtain ⟨bs1, bd1, _, _, hargs1, _, _, hlt1, hval1, _, _, houtSrc1, houtDst1, _⟩ := h1
  obtain ⟨bs2, bd2, _, _, hargs2, _, _, hlt2, hval2, _, _, houtSrc2, houtDst2, _⟩ := h2
  have heq : llvmArgs bs1 bd1 p.1.length p.2.length =
      llvmArgs bs2 bd2 p.1.length p.2.length := hargs1.symm.trans hargs2
  have hbs : bs1 = bs2 := by
    have h := congrArg (fun l : List Value => l[0]?) heq
    simp only [llvmArgs, List.getElem?_cons_zero] at h
    exact Value.ptr.inj (Option.some.inj h)
  have hbd : bd1 = bd2 := by
    have h := congrArg (fun l : List Value => l[2]?) heq
    simp only [llvmArgs, List.getElem?_cons_succ, List.getElem?_cons_zero] at h
    exact Value.ptr.inj (Option.some.inj h)
  have hval : Value.int 64 (BitVec.ofNat 64 y.1) =
      Value.int 64 (BitVec.ofNat 64 y'.1) :=
    Option.some.inj (hval1.symm.trans hval2)
  have hbv : (BitVec.ofNat 64 y.1 : BitVec 64) = BitVec.ofNat 64 y'.1 :=
    eq_of_heq (Value.int.inj hval).2
  have hy1 : (BitVec.ofNat 64 y.1).toNat = y.1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1]
  have hy2 : (BitVec.ofNat 64 y'.1).toNat = y'.1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2]
  have hcount : y.1 = y'.1 := by
    have h := congrArg BitVec.toNat hbv
    rw [hy1, hy2] at h
    exact h
  subst bs2
  subst bd2
  have hlist1 : y.2.1 = y'.2.1 :=
    Option.some.inj (houtSrc1.symm.trans houtSrc2)
  have hlist2 : y.2.2 = y'.2.2 :=
    Option.some.inj (houtDst1.symm.trans houtDst2)
  apply Prod.ext
  · exact hcount
  · apply Prod.ext
    · exact hlist1
    · exact hlist2

def llvmPackModel : LanguageModel PackInput PackOutcome LLVMState Function LLVMOutcome where
  TotalSafe := llvmTotalSafe
  Returns := llvmReturns
  represent := llvmRepresent
  decode := llvmNeutralDecode
  decode_unique := fun h1 h2 => llvmNeutralDecode_unique h1 h2

def llvmInitMem (p : PackInput) : Mem :=
  writeBytes (writeBytes [] 1 p.1) (2 + p.1.length) p.2

def llvmPackState (p : PackInput) : LLVMState :=
  (llvmArgs 1 (2 + p.1.length) p.1.length p.2.length, llvmInitMem p, 1)

def emittedNoCopy : Function where
  name := "noCopy"
  retTy := .int 64
  params := [("%p0", .ptr), ("%p0_len", .int 64), ("%p1", .ptr), ("%p1_len", .int 64)]
  blocks := [{ name := "bb0", instrs := [],
               term := .ret (.int 64) (some (.imm (.int 64 0))) }]

def llvmNoCopyOutcome (p : PackInput) : PackOutcome := (0, p.1, p.2)
def llvmNoCopySpec : DirectedSpec PackInput PackOutcome :=
  { domain := PackDomain, fn := llvmNoCopyOutcome }

theorem llvmPack_returnsOfTotal :
    ReturnsOfTotal SpecTransport.Pack.llvmPackModel := by
  unfold ReturnsOfTotal
  intro m s hsafe
  obtain ⟨⟨n, v, m', hrun⟩, _⟩ := hsafe
  exact ⟨(some v, m'), ⟨n, hrun⟩⟩

theorem llvmPack_covers :
    SpecTransport.Pack.llvmPackModel.Covers SpecTransport.Pack.packSpec := by
  have hbyteSame : ∀ (m : Mem) (addr : Nat) (b : UInt8),
      readByte (writeByte m addr b) addr = some b := by
    intro m addr b
    induction m with
    | nil => simp [writeByte, readByte]
    | cons cell rest ih =>
        obtain ⟨a, b'⟩ := cell
        simp only [writeByte]
        split
        · rename_i h
          simp [readByte, h]
        · rename_i h
          simp only [readByte]
          rw [ite_eq_right h]
          exact ih
  have hbyteOther : ∀ (m : Mem) {addr other : Nat} (b : UInt8),
      addr ≠ other → readByte (writeByte m addr b) other = readByte m other := by
    intro m addr other b h
    induction m with
    | nil => simp [writeByte, readByte, h]
    | cons cell rest ih =>
        obtain ⟨a, b'⟩ := cell
        simp only [writeByte]
        split
        · rename_i ha
          subst ha
          simp [readByte, h]
        · rename_i ha
          by_cases hao : a = other
          · subst hao
            simp [readByte]
          · simp [readByte, hao, ih]
  have hBytesBelow : ∀ (m : Mem) (bs : List UInt8) {start addr : Nat},
      addr < start → readByte (writeBytes m start bs) addr = readByte m addr := by
    intro m bs
    induction bs generalizing m with
    | nil =>
        intro start addr _
        simp only [writeBytes]
    | cons b bs ih =>
        intro start addr h
        simp only [writeBytes]
        rw [ih (writeByte m start b) (start := start + 1) (addr := addr) (by omega)]
        exact hbyteOther m (addr := start) (other := addr) b (by omega)
  have hSeqBelow : ∀ (m : Mem) (bs : List UInt8) (n addr start : Nat),
      addr + n ≤ start →
        readBytes (writeBytes m start bs) addr n = readBytes m addr n := by
    intro m bs n
    induction n with
    | zero =>
        intro addr start _
        simp only [readBytes]
    | succ n ih =>
        intro addr start h
        simp only [readBytes]
        rw [hBytesBelow m bs (start := start) (addr := addr) (by omega)]
        cases hr : readByte m addr with
        | none => rfl
        | some b =>
            rw [ih (addr + 1) start (by omega)]
  have hSame : ∀ (m : Mem) (bs : List UInt8) {addr : Nat},
      readBytes (writeBytes m addr bs) addr bs.length = some bs := by
    intro m bs
    induction bs generalizing m with
    | nil =>
        intro addr
        simp only [List.length_nil, writeBytes, readBytes]
    | cons b bs ih =>
        intro addr
        have ih' := ih (writeByte m addr b) (addr := addr + 1)
        simp only [List.length_cons, writeBytes]
        rw [show bs.length + 1 = Nat.succ bs.length from rfl]
        simp only [readBytes]
        rw [hBytesBelow (writeByte m addr b) bs (start := addr + 1) (addr := addr) (by omega)]
        rw [hbyteSame m addr b]
        simp only [ih']
  unfold LanguageModel.Covers
  intro p _
  refine ⟨llvmPackState p, ?_⟩
  change llvmRepresent p (llvmPackState p)
  refine ⟨1, 2 + p.1.length, by omega, ?_, rfl, ?_, ?_⟩
  · intro i j hi _
    omega
  · change readBytes (llvmInitMem p) 1 p.1.length = some p.1
    unfold llvmInitMem
    rw [hSeqBelow (writeBytes [] 1 p.1) p.2 p.1.length 1 (2 + p.1.length) (by omega)]
    exact hSame [] p.1 (addr := 1)
  · change readBytes (llvmInitMem p) (2 + p.1.length) p.2.length = some p.2
    unfold llvmInitMem
    exact hSame (writeBytes [] 1 p.1) p.2 (addr := 2 + p.1.length)

theorem llvmNoCopy_realises :
    SpecTransport.Pack.llvmPackModel.Realises SpecTransport.Pack.llvmNoCopySpec
      SpecTransport.Pack.emittedNoCopy := by
  have hstep : ∀ (s : LLVMState),
      step noCalls emittedNoCopy (llvmEntry emittedNoCopy s) =
        .ret (some (.int 64 (0 : BitVec 64))) (llvmEntry emittedNoCopy s) := by
    intro s
    simp [step, emittedNoCopy, llvmEntry, EntryState, Function.findBlock, findBlockList,
      Function.entry?, execTerm, evalOperand, Const.toValue]
  have hrun : ∀ (s : LLVMState) (n : Nat),
      runFuel noCalls (n + 1) emittedNoCopy (llvmEntry emittedNoCopy s) =
        some (.ret (some (.int 64 (0 : BitVec 64))) s.2.1) := by
    intro s n
    have hunfold :
        runFuel noCalls (n + 1) emittedNoCopy (llvmEntry emittedNoCopy s) =
          match step noCalls emittedNoCopy (llvmEntry emittedNoCopy s) with
          | .ub => some .ub
          | .ret v s' => some (.ret v s'.mem)
          | .jump s' => runFuel noCalls n emittedNoCopy s' := by
      simp [runFuel]
      rfl
    rw [hunfold, hstep s]
    rfl
  unfold LanguageModel.Realises
  intro p s hp hrep
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ⟨1, .int 64 (0 : BitVec 64), s.2.1, ?_⟩
    simpa using hrun s 0
  · intro n o ho
    cases n with
    | zero => simp [runFuel] at ho
    | succ n =>
        rw [hrun s n] at ho
        cases ho
        exact ⟨.int 64 (0 : BitVec 64), s.2.1, rfl⟩
  · intro o ho
    obtain ⟨n, hrn⟩ := ho
    have hpair : o = (some (.int 64 (0 : BitVec 64)), s.2.1) := by
      cases n with
      | zero => simp [runFuel] at hrn
      | succ n =>
          rw [hrun s n] at hrn
          have h := Option.some.inj hrn
          injection h with hval hmem
          exact Prod.ext hval.symm hmem.symm
    subst o
    change llvmNeutralDecode p s (some (.int 64 (0 : BitVec 64)), s.2.1)
      (0, p.1, p.2)
    obtain ⟨bs, bd, hne, hdisj, hargs, hsrc, hdst⟩ := hrep
    refine ⟨bs, bd, hne, hdisj, hargs, hsrc, hdst, ?_, rfl, rfl, rfl,
      hsrc, hdst, fun _ _ => rfl⟩
    change (0 : Nat) < 2 ^ 64
    decide

end SpecTransport.Pack
