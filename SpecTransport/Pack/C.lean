/-
Cross-language adapter for `packSpec` over the pinned SeaLean source-pinned
`pack_nonzero` kernel: the C source state/outcome views and the representation,
decoding, total-safety, return, and language-model definitions.
-/

import SpecTransport.Core.Interface
import SpecTransport.Pack.Spec
import SpecTransport.Core.Correspondence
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

def cPackPackDecode (p : PackInput) (s : CState) (o : COutcome) (y : PackOutcome) : Prop :=
  y = packF p ∧ ∃ sb db so doff,
    Sealean.C.Source.cPackPre sb db so doff p.1.length p.2.length s.1 s.2 ∧
    Sealean.C.Source.packBytes? s.2 sb so p.1.length = some p.1 ∧
    Sealean.C.Source.packBytes? s.2 db doff p.2.length = some p.2 ∧
    o.1 = .int (((retained p.1).length : Nat) : Int) ∧
    Sealean.C.Source.packBytes? o.2 db doff p.2.length = some (packF p).2.2 ∧
    Sealean.C.Source.packBytes? o.2 sb so p.1.length = some p.1 ∧
    agreesOutside s.2 o.2 (Footprint.range db doff p.2.length)

def cPackNeutralDecode (p : PackInput) (s : CState) (o : COutcome)
    (y : PackOutcome) : Prop :=
  ∃ sb db so doff,
    Sealean.C.Source.cPackPre sb db so doff p.1.length p.2.length s.1 s.2 ∧
    Sealean.C.Source.packBytes? s.2 sb so p.1.length = some p.1 ∧
    Sealean.C.Source.packBytes? s.2 db doff p.2.length = some p.2 ∧
    y.1 < 2 ^ 64 ∧
    o.1 = .int (y.1 : Int) ∧
    Sealean.C.Source.packBytes? o.2 sb so p.1.length = some y.2.1 ∧
    Sealean.C.Source.packBytes? o.2 db doff p.2.length = some y.2.2 ∧
    Sealean.Contracts.agreesOutside s.2 o.2
      (Sealean.Contracts.Footprint.range db doff p.2.length)

def cPackTotalSafe (m : Program) (s : CState) : Prop :=
  ∃ r : SourceResult, AllMaximalSourceRunsReturn m "pack_nonzero" s.1 s.2 r
def cPackReturns (m : Program) (s : CState) (o : COutcome) : Prop :=
  CReturns m "pack_nonzero" s.1 s.2 ⟨o.1, o.2⟩

private theorem cPackPre_eq_of_args {sb db sb' db' : Sealean.Block}
    {so doff so' doff' : Sealean.Offset} {n cap : Nat}
    {args : List Val} {m m' : Mem}
    (h : Sealean.C.Source.cPackPre sb db so doff n cap args m)
    (h' : Sealean.C.Source.cPackPre sb' db' so' doff' n cap args m') :
    sb = sb' ∧ so = so' ∧ db = db' ∧ doff = doff' := by
  have heq : ([Val.ptr sb so, Val.int (n : Int), Val.ptr db doff,
      Val.int (cap : Int)] : List Val) =
      [Val.ptr sb' so', Val.int (n : Int), Val.ptr db' doff',
      Val.int (cap : Int)] :=
    h.1.symm.trans h'.1
  have h0 : (Val.ptr sb so : Val) = Val.ptr sb' so' := by
    have hh := congrArg (fun l : List Val => l.getD 0 .undef) heq
    simpa [List.getD] using hh
  have h2 : (Val.ptr db doff : Val) = Val.ptr db' doff' := by
    have hh := congrArg (fun l : List Val => l.getD 2 .undef) heq
    simpa [List.getD] using hh
  have hsb : sb = sb' := by
    have hh := congrArg (fun v : Val => match v with
      | .ptr b _ => b
      | _ => 0) h0
    simpa using hh
  have hso : so = so' := by
    have hh := congrArg (fun v : Val => match v with
      | .ptr _ o => o
      | _ => 0) h0
    simpa using hh
  have hdb : db = db' := by
    have hh := congrArg (fun v : Val => match v with
      | .ptr b _ => b
      | _ => 0) h2
    simpa using hh
  have hdoff : doff = doff' := by
    have hh := congrArg (fun v : Val => match v with
      | .ptr _ o => o
      | _ => 0) h2
    simpa using hh
  exact ⟨hsb, hso, hdb, hdoff⟩

theorem cPackNeutralDecode_unique {p : PackInput} {s : CState} {o : COutcome}
    {y y' : PackOutcome} (h1 : cPackNeutralDecode p s o y)
    (h2 : cPackNeutralDecode p s o y') : y = y' := by
  rcases h1 with ⟨sb1, db1, so1, doff1, hpre1, hsrc1, hdst1, hlt1,
    hval1, hsrcF1, hdstF1, hframe1⟩
  rcases h2 with ⟨sb2, db2, so2, doff2, hpre2, hsrc2, hdst2, hlt2,
    hval2, hsrcF2, hdstF2, hframe2⟩
  obtain ⟨hsb, hso, hdb, hdoff⟩ := cPackPre_eq_of_args hpre1 hpre2
  subst sb1
  subst so1
  subst db1
  subst doff1
  have hint : (y.1 : Int) = (y'.1 : Int) := by
    have h := hval1.symm.trans hval2
    have hm := congrArg (fun v : Val => match v with
      | .int z => z
      | _ => 0) h
    simpa using hm
  have hy1 : y.1 = y'.1 := by omega
  have hy21 : y.2.1 = y'.2.1 :=
    Option.some.inj (hsrcF1.symm.trans hsrcF2)
  have hy22 : y.2.2 = y'.2.2 :=
    Option.some.inj (hdstF1.symm.trans hdstF2)
  exact Prod.ext hy1 (Prod.ext hy21 hy22)

def cPackModel : LanguageModel PackInput PackOutcome CState Program COutcome where
  TotalSafe := cPackTotalSafe
  Returns := cPackReturns
  represent := cPackRepresent
  decode := cPackNeutralDecode
  decode_unique := by
    intro x s o y y' h1 h2
    exact cPackNeutralDecode_unique h1 h2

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

theorem cPackNeutralDecode_iff_pack {p : PackInput} {s : CState} {o : COutcome}
    {y : PackOutcome} :
    cPackPackDecode p s o y ↔ cPackNeutralDecode p s o y ∧ y = packF p := by
  constructor
  · rintro ⟨hy, sb, db, so, doff, hpre, hsrc, hdst, hval, hdstF, hsrcF, hframe⟩
    have hle : p.1.length ≤ p.2.length := hpre.2.2.2.2.1
    have hcap64 : p.2.length < 2 ^ 64 := hpre.2.2.2.2.2.1
    have hretlen : (retained p.1).length ≤ p.1.length :=
      List.length_filter_le _ _
    have hy64 : (packF p).1 < 2 ^ 64 := by
      dsimp [packF]
      omega
    refine ⟨?_, hy⟩
    rw [hy]
    refine ⟨sb, db, so, doff, hpre, hsrc, hdst, hy64, ?_, ?_, ?_, hframe⟩
    · simpa [packF] using hval
    · simpa [packF] using hsrcF
    · exact hdstF
  · rintro ⟨hN, hy⟩
    rcases hN with ⟨sb, db, so, doff, hpre, hsrc, hdst, hy64, hval,
      hsrcF, hdstF, hframe⟩
    refine ⟨hy, sb, db, so, doff, hpre, hsrc, hdst, ?_, ?_, ?_, hframe⟩
    · rw [hy] at hval
      simpa [packF] using hval
    · rw [hy] at hdstF
      exact hdstF
    · rw [hy] at hsrcF
      simpa [packF] using hsrcF

theorem cPack_neutral_observation_eq_packF {p : PackInput} {s : CState} {o : COutcome}
    {y : PackOutcome} {sb db : Sealean.Block} {so doff : Sealean.Offset}
    (hpre : Sealean.C.Source.cPackPre sb db so doff p.1.length p.2.length s.1 s.2)
    (hN : cPackNeutralDecode p s o y)
    (hpost : Sealean.C.Source.cPackPost sb db so doff p.1.length p.2.length
      s.1 s.2 o.1 o.2) : y = packF p := by
  rcases hN with ⟨sb', db', so', doff', hpre', hsrc, hdst, hy64, hval,
    hsrcF, hdstF, hframe⟩
  obtain ⟨hsb, hso, hdb, hdoff⟩ := cPackPre_eq_of_args hpre hpre'
  subst sb'
  subst so'
  subst db'
  subst doff'
  rcases hpost with ⟨x, d, hx, hd, hv, hdstPost, hsrcPost⟩
  have hxEq : x = p.1 := by
    rw [hx] at hsrc
    exact Option.some.inj hsrc
  have hdEq : d = p.2 := by
    rw [hd] at hdst
    exact Option.some.inj hdst
  have hv' : o.1 = .int (((retained p.1).length : Nat) : Int) := by
    rw [hv, hxEq, retainedBytes_eq_retained]
  have hint : (y.1 : Int) = ((retained p.1).length : Int) := by
    have h := hval.symm.trans hv'
    have hm := congrArg (fun v : Val => match v with
      | .int z => z
      | _ => 0) h
    simpa using hm
  have hy1 : y.1 = (retained p.1).length := by omega
  have hy21 : y.2.1 = p.1 :=
    (Option.some.inj (hsrcF.symm.trans hsrcPost)).trans hxEq
  have hy22 : y.2.2 = retained p.1 ++ p.2.drop (retained p.1).length := by
    have h : y.2.2 = retainedBytes x ++ d.drop (retainedBytes x).length :=
      Option.some.inj (hdstF.symm.trans hdstPost)
    rw [hxEq, hdEq, retainedBytes_eq_retained] at h
    exact h
  have hy1' : y.1 = (packF p).1 := by
    simpa [packF] using hy1
  have hy21' : y.2.1 = (packF p).2.1 := by
    simpa [packF] using hy21
  have hy22' : y.2.2 = (packF p).2.2 := by
    simpa [packF] using hy22
  exact Prod.ext hy1' (Prod.ext hy21' hy22')

theorem cPack_returnsOfTotal : ReturnsOfTotal SpecTransport.Pack.cPackModel := by
  intro m s hsafe
  change ∃ r : SourceResult, AllMaximalSourceRunsReturn m "pack_nonzero" s.1 s.2 r at hsafe
  rcases hsafe with ⟨r, hAll⟩
  rcases hAll with ⟨f, hlookup, hhalts, _, _, _⟩
  refine ⟨(r.v, r.mem), f, hlookup, hhalts⟩

theorem cPack_realises :
    SpecTransport.Pack.cPackModel.Realises SpecTransport.Pack.packSpec
      Sealean.C.Source.cPackProgram := by
  intro p s hp hrep
  rcases hp with ⟨hle, hlt1, hlt2, h63⟩
  rcases hrep with ⟨sb, db, so, doff, hpre, hsrc, hdst⟩
  obtain ⟨r, hAll, hPost, hFrame⟩ :=
    Sealean.C.Source.cPack_result sb db so doff p.1.length p.2.length hpre
  have hAllKeep := hAll
  refine ⟨⟨r, hAllKeep⟩, ?_⟩
  intro o hret
  change Sealean.C.Source.CReturns cPackProgram "pack_nonzero" s.1 s.2
    ⟨o.1, o.2⟩ at hret
  rcases hret with ⟨f1, hlookup1, hhalts1⟩
  rcases hAll with ⟨f0, hlookup0, hhalts0, huniq, hfault, hdiv⟩
  have hf : f0 = f1 := by
    rw [hlookup0] at hlookup1
    exact Option.some.inj hlookup1
  have hhalts1' : SHaltsTo (initState f0 cPackProgram s.1 s.2) (.ret o.1 o.2) := by
    rw [hf]
    exact hhalts1
  obtain ⟨ho1, ho2⟩ := huniq o.1 o.2 hhalts1'
  rcases hPost with ⟨x, d, hx, hd, hv, hdstPost, hsrcPost⟩
  have hxEq : x = p.1 := by
    rw [hx] at hsrc
    exact Option.some.inj hsrc
  have hdEq : d = p.2 := by
    rw [hd] at hdst
    exact Option.some.inj hdst
  have hy64 : (packF p).1 < 2 ^ 64 := by
    have hretlen : (retained p.1).length ≤ p.1.length :=
      List.length_filter_le _ _
    dsimp [packF]
    omega
  have hval : o.1 = .int ((packF p).1 : Int) := by
    rw [ho1, hv, hxEq, retainedBytes_eq_retained]
    rfl
  have hsrcFinal : packBytes? o.2 sb so p.1.length = some (packF p).2.1 := by
    rw [ho2, hsrcPost, hxEq]
    rfl
  have hdstFinal : packBytes? o.2 db doff p.2.length = some (packF p).2.2 := by
    rw [ho2, hdstPost, hxEq, hdEq, retainedBytes_eq_retained]
    rfl
  change cPackNeutralDecode p s o (packF p)
  exact ⟨sb, db, so, doff, hpre, hsrc, hdst, hy64, hval, hsrcFinal,
    hdstFinal, by rw [ho2]; exact hFrame⟩

end SpecTransport.Pack
