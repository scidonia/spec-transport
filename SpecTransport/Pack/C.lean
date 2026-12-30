/-
Cross-language adapter for `packSpec` over the pinned SeaLean source-pinned
`pack_nonzero` kernel: the C source state/outcome views and the representation,
decoding, total-safety, return, and language-model definitions.
-/

import SpecTransport.Core.Interface
import SpecTransport.Pack.Spec
import Sealean.C.Source.PackNonzero
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion

namespace SpecTransport.Pack

open Sealean
open Sealean.C.Source
open Sealean.Contracts

abbrev CState := List Val × Mem
abbrev COutcome := Val × Mem

def cPackRepresent (p : PackInput) (s : CState) : Prop :=
  ∃ sb db so doff,
    Sealean.C.Source.cPackPre sb db so doff p.1.length p.2.length s.1 s.2 ∧
    Sealean.C.Source.packBytes? s.2 sb so p.1.length = some p.1 ∧
    Sealean.C.Source.packBytes? s.2 db doff p.2.length = some p.2

def cPackDecode (p : PackInput) (s : CState) (o : COutcome) (y : PackOutcome) : Prop :=
  y = packF p ∧ ∃ sb db so doff,
    Sealean.C.Source.cPackPre sb db so doff p.1.length p.2.length s.1 s.2 ∧
    Sealean.C.Source.packBytes? s.2 sb so p.1.length = some p.1 ∧
    Sealean.C.Source.packBytes? s.2 db doff p.2.length = some p.2 ∧
    o.1 = .int (((retained p.1).length : Nat) : Int) ∧
    Sealean.C.Source.packBytes? o.2 db doff p.2.length = some (packF p).2.2 ∧
    Sealean.C.Source.packBytes? o.2 sb so p.1.length = some p.1 ∧
    agreesOutside s.2 o.2 (Footprint.range db doff p.2.length)

def cPackTotalSafe (m : Program) (s : CState) : Prop :=
  ∃ r : SourceResult, AllMaximalSourceRunsReturn m "pack_nonzero" s.1 s.2 r
def cPackReturns (m : Program) (s : CState) (o : COutcome) : Prop :=
  CReturns m "pack_nonzero" s.1 s.2 ⟨o.1, o.2⟩

def cPackModel : LanguageModel PackInput PackOutcome CState Program COutcome where
  TotalSafe := cPackTotalSafe
  Returns := cPackReturns
  represent := cPackRepresent
  decode := cPackDecode
  decode_unique := by intro x s o y y' h1 h2; exact h1.1.trans h2.1.symm

/-! ## Coverage of the shared input domain -/

private def cPackSrcAlloc (p : PackInput) : Alloc :=
  { size := p.1.length
    data := fun j => .byte (p.1.getD j 0)
    writable := fun _ => true }

private def cPackDstAlloc (p : PackInput) : Alloc :=
  { size := p.2.length
    data := fun j => .byte (p.2.getD j 0)
    writable := fun _ => true }

private def cPackMem (p : PackInput) : Mem :=
  { blocks := fun b =>
      if b = 1 then some (cPackSrcAlloc p)
      else if b = 2 then some (cPackDstAlloc p)
      else none
    next := 3 }

private def cPackState (p : PackInput) : CState :=
  ([.ptr 1 0, .int (p.1.length : Int), .ptr 2 0, .int (p.2.length : Int)],
   cPackMem p)

private theorem cPackMem_blocks_one (p : PackInput) :
    (cPackMem p).blocks 1 = some (cPackSrcAlloc p) := by
  simp [cPackMem]

private theorem cPackMem_blocks_two (p : PackInput) :
    (cPackMem p).blocks 2 = some (cPackDstAlloc p) := by
  simp [cPackMem]

private theorem cPackMem_cell_one (p : PackInput) {j : Nat} (hj : j < p.1.length) :
    (cPackMem p).cell? 1 j = some (.byte (p.1.getD j 0)) := by
  unfold Mem.cell?
  rw [cPackMem_blocks_one]
  simp [cPackSrcAlloc, hj]

private theorem cPackMem_cell_two (p : PackInput) {j : Nat} (hj : j < p.2.length) :
    (cPackMem p).cell? 2 j = some (.byte (p.2.getD j 0)) := by
  unfold Mem.cell?
  rw [cPackMem_blocks_two]
  simp [cPackDstAlloc, hj]

private theorem cPack_packByte_one (p : PackInput) (j : Nat) (hj : j < p.1.length) :
    packByte? (cPackMem p) 1 j = some (p.1.getD j 0) := by
  unfold packByte?
  rw [cPackMem_cell_one p hj]

private theorem cPack_packByte_two (p : PackInput) (j : Nat) (hj : j < p.2.length) :
    packByte? (cPackMem p) 2 j = some (p.2.getD j 0) := by
  unfold packByte?
  rw [cPackMem_cell_two p hj]

private theorem packBytes?_succ_eq (m : Mem) (b : Block) (o : Offset) (n : Nat) :
    packBytes? m b o (n + 1) =
      match packByte? m b o, packBytes? m b (o + 1) n with
      | some x, some xs => some (x :: xs)
      | _, _ => none := rfl

private theorem packBytes?_of_cells (m : Mem) (b : Block) :
    ∀ (len : Nat) (o : Offset) (xs : List UInt8), xs.length = len →
      (∀ j, j < len → packByte? m b (o + j) = some (xs.getD j 0)) →
      packBytes? m b o len = some xs := by
  intro len
  induction len with
  | zero =>
      intro o xs hlen _
      cases xs with
      | nil => rfl
      | cons x rest => simp at hlen
  | succ n ih =>
      intro o xs hlen hcells
      cases xs with
      | nil => simp at hlen
      | cons x rest =>
          have h0 : packByte? m b o = some x := by
            have := hcells 0 (Nat.succ_pos n)
            simpa using this
          have hrestlen : rest.length = n := by simpa using hlen
          have hrestcells : ∀ j, j < n →
              packByte? m b (o + 1 + j) = some (rest.getD j 0) := by
            intro j hj
            have h := hcells (j + 1) (Nat.succ_lt_succ hj)
            have hoff : o + (j + 1) = o + 1 + j := by
              rw [Nat.add_comm j 1, Nat.add_assoc]
            rw [hoff] at h
            simpa [List.getD_cons_succ] using h
          have ihrest := ih (o + 1) rest hrestlen hrestcells
          rw [packBytes?_succ_eq, h0, ihrest]

private theorem cPack_packBytes_one (p : PackInput) :
    packBytes? (cPackMem p) 1 0 p.1.length = some p.1 := by
  apply packBytes?_of_cells
  · rfl
  · intro j hj
    have h := cPack_packByte_one p j hj
    simpa using h

private theorem cPack_packBytes_two (p : PackInput) :
    packBytes? (cPackMem p) 2 0 p.2.length = some p.2 := by
  apply packBytes?_of_cells
  · rfl
  · intro j hj
    have h := cPack_packByte_two p j hj
    simpa using h

private theorem cPackPre_cPackMem (p : PackInput) (hp : PackDomain p) :
    Sealean.C.Source.cPackPre 1 2 0 0 p.1.length p.2.length
      (cPackState p).1 (cPackState p).2 := by
  rcases hp with ⟨hle, hlt1, hlt2, h63⟩
  unfold Sealean.C.Source.cPackPre cPackState
  refine ⟨rfl, by decide, by decide, by decide, hle, hlt2, h63, ?_, ?_, ?_, ?_⟩
  · refine ⟨cPackSrcAlloc p, cPackMem_blocks_one p, ?_⟩
    simp [cPackSrcAlloc]
  · refine ⟨cPackDstAlloc p, cPackMem_blocks_two p, ?_, ?_⟩
    · simp [cPackDstAlloc]
    · intro i hi
      simp [cPackDstAlloc]
  · intro i hi
    refine ⟨p.1.getD i 0, ?_⟩
    have h := cPack_packByte_one p i hi
    simpa using h
  · intro i hi
    refine ⟨p.2.getD i 0, ?_⟩
    have h := cPack_packByte_two p i hi
    simpa using h

theorem cPack_covers :
    SpecTransport.Pack.cPackModel.Covers SpecTransport.Pack.packSpec := by
  unfold LanguageModel.Covers
  intro p hp
  have hp' : PackDomain p := by simpa [packSpec] using hp
  refine ⟨cPackState p, ?_⟩
  change cPackRepresent p (cPackState p)
  exact ⟨1, 2, 0, 0, cPackPre_cPackMem p hp',
    cPack_packBytes_one p, cPack_packBytes_two p⟩

/-! ## Realisation of the shared specification -/

private theorem retainedBytes_eq_retained (x : List UInt8) :
    Sealean.C.Source.retainedBytes x = SpecTransport.Pack.retained x := rfl

theorem cPack_realises :
    SpecTransport.Pack.cPackModel.Realises SpecTransport.Pack.packSpec
      Sealean.C.Source.cPackProgram := by
  unfold LanguageModel.Realises
  intro p s hp hrep
  have hp' : PackDomain p := by simpa [packSpec] using hp
  change cPackTotalSafe cPackProgram s ∧
    ∀ o, cPackReturns cPackProgram s o →
      cPackDecode p s o (packSpec.fn p)
  rcases hrep with ⟨sb, db, so, doff, hpre, hsrc, hdst⟩
  obtain ⟨r, hAll, hPost, hFrame⟩ :=
    Sealean.C.Source.cPack_result sb db so doff p.1.length p.2.length hpre
  constructor
  · exact ⟨r, hAll⟩
  · intro o hret
    have hret' := hret
    unfold cPackReturns Sealean.C.Source.CReturns at hret'
    rcases hret' with ⟨f, hlookup, hhalts⟩
    have hAll' := hAll
    unfold Sealean.C.Source.AllMaximalSourceRunsReturn at hAll'
    rcases hAll' with ⟨f0, hlookup0, _, huniq0, _⟩
    have hf : f = f0 := by
      rw [hlookup] at hlookup0
      exact Option.some.inj hlookup0
    subst f
    obtain ⟨hv, hm⟩ := huniq0 o.1 o.2 hhalts
    rcases hPost with ⟨x, d, hx, hd, hvpost, hdstpost, hsrcpost⟩
    have hx_eq : x = p.1 := by
      rw [hsrc] at hx
      exact (Option.some.inj hx).symm
    have hd_eq : d = p.2 := by
      rw [hdst] at hd
      exact (Option.some.inj hd).symm
    have hretval : o.1 = .int (((retained p.1).length : Nat) : Int) := by
      calc
        o.1 = r.v := hv
        _ = .int (((retainedBytes x).length : Nat) : Int) := hvpost
        _ = .int (((retained p.1).length : Nat) : Int) := by
              rw [hx_eq, retainedBytes_eq_retained]
    have hdest : packBytes? o.2 db doff p.2.length = some (packF p).2.2 := by
      rw [hm]
      have h := hdstpost
      rw [hx_eq, hd_eq, retainedBytes_eq_retained] at h
      simpa [packF] using h
    have hsource : packBytes? o.2 sb so p.1.length = some p.1 := by
      rw [hm]
      have h := hsrcpost
      rw [hx_eq] at h
      exact h
    have hframe' : agreesOutside s.2 o.2 (Footprint.range db doff p.2.length) := by
      rw [hm]
      exact hFrame
    change cPackDecode p s o (packSpec.fn p)
    unfold cPackDecode
    refine ⟨rfl, sb, db, so, doff, hpre, hsrc, hdst, hretval, hdest, hsource, hframe'⟩

end SpecTransport.Pack
