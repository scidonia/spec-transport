/-
Negative controls for the LLVM adapter: neutral-decoder mutation rejections on
concrete witness memories, and UB/divergence functions that no total realiser
or return proof admits.
-/

import SpecTransport.Core.Interface
import SpecTransport.Pack.Spec
import SpecTransport.Pack.LLVM
import LeanLLVM.Semantics
import LeanLLVM.Refinement.Relation

namespace SpecTransport.Tests

open LeanLLVM
open SpecTransport.Pack

def emittedUb : Function where
  name := "ub"
  retTy := .int 64
  params := [("%p0", .ptr), ("%p0_len", .int 64), ("%p1", .ptr), ("%p1_len", .int 64)]
  blocks := [{ name := "bb0", instrs := [], term := .unreachable }]

def emittedLoop : Function where
  name := "loop"
  retTy := .int 64
  params := [("%p0", .ptr), ("%p0_len", .int 64), ("%p1", .ptr), ("%p1_len", .int 64)]
  blocks := [{ name := "bb0", instrs := [], term := .br "bb0" }]

def packWitnessInput : PackInput := ([7,0,9],[40,41,42,43])
def packWitnessS : LLVMState := llvmPackState packWitnessInput
def packWitnessCanonicalMem : Mem :=
  writeBytes (writeBytes [] 1 packWitnessInput.1) 5 [7,9,42,43]
def packWitnessReversedMem : Mem :=
  writeBytes (writeBytes [] 1 packWitnessInput.1) 5 [9,7,42,43]
def packWitnessCorruptSuffixMem : Mem :=
  writeBytes (writeBytes [] 1 packWitnessInput.1) 5 [7,9,42,99]
def packWitnessModifiedSourceMem : Mem :=
  writeBytes (writeBytes [] 1 [7,1,9]) 5 [7,9,42,43]
def packWitnessOutOfFrameMem : Mem :=
  writeBytes packWitnessCanonicalMem 64 [99]

theorem llvm_decoder_mutation_controls :
    let s := packWitnessS;
    (llvmNeutralDecode packWitnessInput s (some (.int 64 (BitVec.ofNat 64 2)), packWitnessCanonicalMem)
        (packF packWitnessInput) ∧
      llvmNeutralDecode packWitnessInput s (some (.int 64 (BitVec.ofNat 64 2)), packWitnessReversedMem)
        (2, [7,0,9], [9,7,42,43]) ∧
      ¬ llvmNeutralDecode packWitnessInput s (some (.int 64 (BitVec.ofNat 64 2)), packWitnessReversedMem)
        (packF packWitnessInput) ∧
      ¬ llvmNeutralDecode packWitnessInput s (some (.int 64 (BitVec.ofNat 64 1)), packWitnessCanonicalMem)
        (packF packWitnessInput) ∧
      ¬ llvmNeutralDecode packWitnessInput s (some (.int 64 (BitVec.ofNat 64 2)), packWitnessModifiedSourceMem)
        (packF packWitnessInput) ∧
      ¬ llvmNeutralDecode packWitnessInput s (some (.int 64 (BitVec.ofNat 64 2)), packWitnessCorruptSuffixMem)
        (packF packWitnessInput) ∧
      ¬ llvmNeutralDecode packWitnessInput s (some (.int 64 (BitVec.ofNat 64 2)), packWitnessOutOfFrameMem)
        (packF packWitnessInput)) := by
  dsimp only
  have readByte_writeByte_other : ∀ (m : Mem) (addr other : Nat) (b : UInt8),
      addr ≠ other → readByte (writeByte m addr b) other = readByte m other := by
    intro m
    induction m with
    | nil =>
        intro addr other b h
        simp [writeByte, readByte, h]
    | cons cell rest ih =>
        obtain ⟨a, b'⟩ := cell
        intro addr other b h
        simp only [writeByte]
        split
        · rename_i ha
          subst ha
          simp [readByte, h]
        · rename_i ha
          by_cases hao : a = other
          · subst hao
            simp [readByte]
          · simp [readByte, hao, ih addr other b h]
  have readByte_writeBytes_off : ∀ (m : Mem) (bs : List UInt8)
      (start addr : Nat),
      (∀ k, k < bs.length → addr ≠ start + k) →
      readByte (writeBytes m start bs) addr = readByte m addr := by
    intro m bs start addr
    revert m start addr
    induction bs with
    | nil =>
        intro m start addr h
        rfl
    | cons b bs ih =>
        intro m start addr h
        rw [show writeBytes m start (b :: bs) =
            writeBytes (writeByte m start b) (start + 1) bs from rfl]
        rw [ih (writeByte m start b) (start + 1) addr (by
          intro k hk
          have hk' := h (k + 1) (by simp [hk])
          omega)]
        exact readByte_writeByte_other m start addr b (by
          have := h 0 (by simp)
          omega)
  have frame_replace : ∀ (pre : Mem) (bs bs' : List UInt8) (start a : Nat),
      bs'.length = bs.length →
      (∀ k, k < bs.length → a ≠ start + k) →
      readByte (writeBytes pre start bs') a =
        readByte (writeBytes pre start bs) a := by
    intro pre bs bs' start a hlen h
    rw [readByte_writeBytes_off pre bs' start a (by
          intro k hk
          apply h k
          omega),
        readByte_writeBytes_off pre bs start a h]
  have hy1 : (packF packWitnessInput).1 = 2 := by decide
  have hy21 : (packF packWitnessInput).2.1 = [7,0,9] := by decide
  have hy22 : (packF packWitnessInput).2.2 = [7,9,42,43] := by decide
  have hreadInitSrc : readBytes packWitnessS.2.1 1 packWitnessInput.1.length =
      some [7,0,9] := by decide
  have hreadInitDst : readBytes packWitnessS.2.1 5 packWitnessInput.2.length =
      some [40,41,42,43] := by decide
  have hreadCanonSrc : readBytes packWitnessCanonicalMem 1 packWitnessInput.1.length =
      some [7,0,9] := by decide
  have hreadCanonDst : readBytes packWitnessCanonicalMem 5 packWitnessInput.2.length =
      some [7,9,42,43] := by decide
  have hreadRevSrc : readBytes packWitnessReversedMem 1 packWitnessInput.1.length =
      some [7,0,9] := by decide
  have hreadRevDst : readBytes packWitnessReversedMem 5 packWitnessInput.2.length =
      some [9,7,42,43] := by decide
  have hreadModSrc : readBytes packWitnessModifiedSourceMem 1 packWitnessInput.1.length =
      some [7,1,9] := by decide
  have hreadCorruptDst : readBytes packWitnessCorruptSuffixMem 5 packWitnessInput.2.length =
      some [7,9,42,99] := by decide
  have hreadOutFrame64 : readByte packWitnessOutOfFrameMem 64 = some 99 := by decide
  have hreadInit64 : readByte packWitnessS.2.1 64 = none := by decide
  have hcanonFrame : ∀ a, (∀ j, j < packWitnessInput.2.length →
      a ≠ 5 + j) →
      readByte packWitnessCanonicalMem a = readByte packWitnessS.2.1 a := by
    intro a ha
    change readByte (writeBytes (writeBytes [] 1 [7,0,9]) 5 [7,9,42,43]) a =
      readByte (writeBytes (writeBytes [] 1 [7,0,9]) 5 [40,41,42,43]) a
    exact frame_replace (writeBytes [] 1 [7,0,9]) [40,41,42,43] [7,9,42,43] 5 a
      (by decide) (by
        intro k hk
        apply ha k
        simpa [packWitnessInput] using hk)
  have base_pin : ∀ {baseSrc baseDst : Nat},
      packWitnessS.1 = llvmArgs baseSrc baseDst
        packWitnessInput.1.length packWitnessInput.2.length →
        baseSrc = 1 ∧ baseDst = 5 := by
    intro baseSrc baseDst h
    have h0 := congrArg (fun l : List Value => l[0]?) h
    have h2 := congrArg (fun l : List Value => l[2]?) h
    simp only [packWitnessS, llvmPackState, llvmInitMem, packWitnessInput,
      llvmArgs, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.length_cons, List.length_nil, Nat.reduceAdd,
      Option.some.injEq, Value.ptr.injEq] at h0 h2
    exact ⟨by omega, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨1, 5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · intro i j hi hj
      simp [packWitnessInput] at hi hj
      omega
    · decide
    · exact hreadInitSrc
    · exact hreadInitDst
    · decide
    · rw [hy1]
    · decide
    · decide
    · rw [hy21]
      exact hreadCanonSrc
    · rw [hy22]
      exact hreadCanonDst
    · intro a hcond
      exact hcanonFrame a hcond
  · refine ⟨1, 5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · intro i j hi hj
      simp [packWitnessInput] at hi hj
      omega
    · decide
    · exact hreadInitSrc
    · exact hreadInitDst
    · decide
    · decide
    · decide
    · decide
    · exact hreadRevSrc
    · exact hreadRevDst
    · intro a hcond
      change readByte (writeBytes (writeBytes [] 1 [7,0,9]) 5 [9,7,42,43]) a =
        readByte (writeBytes (writeBytes [] 1 [7,0,9]) 5 [40,41,42,43]) a
      exact frame_replace (writeBytes [] 1 [7,0,9]) [40,41,42,43] [9,7,42,43] 5 a
        (by decide) (by
          intro k hk
          apply hcond k
          simpa [packWitnessInput] using hk)
  · intro h
    obtain ⟨baseSrc, baseDst, _hdist, _hdisj, hargs, _hsrc, _hdst, _hy1,
      _hret, _hlen1, _hlen2, _houtSrc, houtDst, _hframe⟩ := h
    obtain ⟨hb1, hb2⟩ := base_pin hargs
    subst baseSrc
    subst baseDst
    dsimp only at houtDst
    rw [hy22, hreadRevDst] at houtDst
    exact absurd houtDst (by decide)
  · intro h
    obtain ⟨baseSrc, baseDst, _hdist, _hdisj, _hargs, _hsrc, _hdst, _hy1,
      hret, _hlen1, _hlen2, _houtSrc, _houtDst, _hframe⟩ := h
    rw [hy1] at hret
    exact absurd hret (by decide)
  · intro h
    obtain ⟨baseSrc, baseDst, _hdist, _hdisj, hargs, _hsrc, _hdst, _hy1,
      _hret, _hlen1, _hlen2, houtSrc, _houtDst, _hframe⟩ := h
    obtain ⟨hb1, hb2⟩ := base_pin hargs
    subst baseSrc
    subst baseDst
    dsimp only at houtSrc
    rw [hy21, hreadModSrc] at houtSrc
    exact absurd houtSrc (by decide)
  · intro h
    obtain ⟨baseSrc, baseDst, _hdist, _hdisj, hargs, _hsrc, _hdst, _hy1,
      _hret, _hlen1, _hlen2, _houtSrc, houtDst, _hframe⟩ := h
    obtain ⟨hb1, hb2⟩ := base_pin hargs
    subst baseSrc
    subst baseDst
    dsimp only at houtDst
    rw [hy22, hreadCorruptDst] at houtDst
    exact absurd houtDst (by decide)
  · intro h
    obtain ⟨baseSrc, baseDst, _hdist, _hdisj, hargs, _hsrc, _hdst, _hy1,
      _hret, _hlen1, _hlen2, _houtSrc, _houtDst, hframe⟩ := h
    obtain ⟨hb1, hb2⟩ := base_pin hargs
    subst baseSrc
    subst baseDst
    have hcond : ∀ j, j < packWitnessInput.2.length → (64 : Nat) ≠ 5 + j := by
      intro j hj
      simp [packWitnessInput] at hj
      omega
    have hfr := hframe 64 hcond
    dsimp only at hfr
    rw [hreadOutFrame64, hreadInit64] at hfr
    exact absurd hfr (by decide)

theorem llvm_ub_and_divergence_controls :
    (∃ s : LLVMState,
      llvmRepresent packWitnessInput s ∧
      runFuel noCalls 1 emittedUb (llvmEntry emittedUb s) = some .ub ∧
      ¬ llvmTotalSafe emittedUb s ∧
      ∀ o, ¬ llvmReturns emittedUb s o ∧
      ¬ llvmPackModel.Realises packSpec emittedUb) ∧
    (∃ s : LLVMState,
      llvmRepresent packWitnessInput s ∧
      (∀ n, runFuel noCalls n emittedLoop (llvmEntry emittedLoop s) = none) ∧
      ¬ llvmTotalSafe emittedLoop s ∧
      ∀ o, ¬ llvmReturns emittedLoop s o ∧
      ¬ llvmPackModel.Realises packSpec emittedLoop) := by
  have hrep : llvmRepresent packWitnessInput packWitnessS := by
    refine ⟨1, 5, ?_, ?_, ?_, ?_, ?_⟩
    · decide
    · intro i j hi hj
      simp [packWitnessInput] at hi hj
      omega
    · decide
    · decide
    · decide
  have hdom : PackDomain packWitnessInput := by
    unfold PackDomain packWitnessInput
    decide
  constructor
  · have hub : runFuel noCalls 1 emittedUb (llvmEntry emittedUb packWitnessS) = some .ub := by
      simp [runFuel, step, emittedUb, Function.findBlock, findBlockList,
        Function.entry?, llvmEntry, LeanLLVM.Refinement.EntryState, denoteCode,
        denoteRun, State.bindAll, execTerm]
    have hnotsafeUb : ¬ llvmTotalSafe emittedUb packWitnessS := by
      intro hsafe
      obtain ⟨_, hall⟩ := hsafe
      obtain ⟨v, m', hv⟩ := hall 1 .ub hub
      cases hv
    refine ⟨packWitnessS, hrep, hub, hnotsafeUb, ?_⟩
    · intro o
      refine ⟨?_, ?_⟩
      · intro hret
        obtain ⟨n, hn⟩ := hret
        have heq := runFuel_outcome_unique hub hn
        cases heq
      · intro hreal
        exact hnotsafeUb ((hreal packWitnessInput packWitnessS hdom hrep).1)
  · have loop_none : ∀ (n : Nat) (st : State), st.pc = "bb0" →
        runFuel noCalls n emittedLoop st = none := by
      intro n
      induction n with
      | zero =>
          intro st _
          rfl
      | succ n ih =>
          intro st hpc
          have hstep : step noCalls emittedLoop st =
              .jump { st with pc := "bb0", pre := some st.pc } := by
            cases st with
            | mk env mem next pc pre =>
                simp_all [step, emittedLoop, Function.findBlock, findBlockList,
                  denoteCode, denoteRun, State.bindAll, execTerm]
          simp only [runFuel, hstep]
          exact ih _ (by simp)
    have hpc0 : (llvmEntry emittedLoop packWitnessS).pc = "bb0" := by
      simp [llvmEntry, LeanLLVM.Refinement.EntryState, emittedLoop, Function.entry?]
    have hnone : ∀ n, runFuel noCalls n emittedLoop
        (llvmEntry emittedLoop packWitnessS) = none :=
      fun n => loop_none n _ hpc0
    have hnotsafe : ¬ llvmTotalSafe emittedLoop packWitnessS := by
      intro hsafe
      obtain ⟨hret, _⟩ := hsafe
      obtain ⟨n, v, m', hn⟩ := hret
      have hz := hnone n
      rw [hn] at hz
      cases hz
    refine ⟨packWitnessS, hrep, hnone, hnotsafe, ?_⟩
    · intro o
      refine ⟨?_, ?_⟩
      · intro hret
        obtain ⟨n, hn⟩ := hret
        have hz := hnone n
        rw [hn] at hz
        cases hz
      · intro hreal
        exact hnotsafe ((hreal packWitnessInput packWitnessS hdom hrep).1)

end SpecTransport.Tests
