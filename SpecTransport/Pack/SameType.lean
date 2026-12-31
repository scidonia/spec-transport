/-
Open CTT models for the LLVM adapter, the conservative extension of the
C/Zig language family by an LLVM tag, the Zig/LLVM and C/LLVM equality
judgments, and the no-copy tagged-PER membership and non-equality.
-/

import SpecTransport.Pack.OpenCTT
import SpecTransport.Pack.LLVM
import SpecTransport.Pack.ZigToLLVM
import SpecTransport.Pack.C
import SpecTransport.Pack.Zig
import SpecTransport.Core.Correspondence
import SpecTransport.Core.OpenCTTBridge
import OpenCTT.Core.Extension
import OpenCTT.Core.Realisation
import OpenCTT.Core.Support

namespace SpecTransport.Pack

def llvmOpenModel : OpenCTT.Model PackBehaviour :=
  openModelOf llvmPackModel PackDomain llvmPack_covers llvmPack_returnsOfTotal

def packFamilyLLVM : (Fin 2 ⊕ Fin 1) → OpenCTT.Model PackBehaviour :=
  OpenCTT.extendFamily packFamily (fun _ : Fin 1 => llvmOpenModel)

def packFamilyLLVMIncl (x : OpenCTT.Tagged packFamily) : OpenCTT.Tagged packFamilyLLVM :=
  OpenCTT.taggedInclusion (L := packFamily) (E := fun _ : Fin 1 => llvmOpenModel) x

theorem llvm_zig_agree :
    Agree zigPackModel llvmPackModel PackDomain
      Zigolean.Theory.Source.packNonzeroCore Zigolean.Lowering.Pack.emittedPack := by
  exact agree_of_realisesOn zigPackModel llvmPackModel PackDomain
    ((realises_iff_realisesOn zigPackModel packSpec
      Zigolean.Theory.Source.packNonzeroCore).mp zig_control_realises)
    ((realises_iff_realisesOn llvmPackModel packSpec
      Zigolean.Lowering.Pack.emittedPack).mp llvmPack_realises)

theorem pack_zig_llvm_same :
    OpenCTT.Same zigOpenModel llvmOpenModel
      Zigolean.Theory.Source.packNonzeroCore Zigolean.Lowering.Pack.emittedPack := by
  exact (openCTT_same_iff_agree zigPackModel llvmPackModel PackDomain
    zigPack_covers zigPack_returnsOfTotal llvmPack_covers
    llvmPack_returnsOfTotal).mpr llvm_zig_agree

theorem pack_c_llvm_same_and_agree :
    OpenCTT.Same cOpenModel llvmOpenModel
      Sealean.C.Source.cPackProgram Zigolean.Lowering.Pack.emittedPack ∧
    Agree cPackModel llvmPackModel PackDomain
      Sealean.C.Source.cPackProgram Zigolean.Lowering.Pack.emittedPack := by
  have hsame : OpenCTT.Same cOpenModel llvmOpenModel
      Sealean.C.Source.cPackProgram Zigolean.Lowering.Pack.emittedPack :=
    OpenCTT.same_trans pack_c_zig_same pack_zig_llvm_same
  refine ⟨hsame, ?_⟩
  exact (openCTT_same_iff_agree cPackModel llvmPackModel PackDomain
    cPack_covers cPack_returnsOfTotal llvmPack_covers
    llvmPack_returnsOfTotal).mp hsame

theorem packFamilyLLVM_preserves_old :
    (∀ ℓ : Fin 2, packFamilyLLVM (Sum.inl ℓ) = packFamily ℓ) ∧
    (∀ x y : OpenCTT.Tagged packFamily, OpenCTT.taggedRel packFamilyLLVM (packFamilyLLVMIncl x) (packFamilyLLVMIncl y) ↔ OpenCTT.taggedRel packFamily x y) ∧
    (∀ x : OpenCTT.Tagged packFamily, OpenCTT.PER.Mem (OpenCTT.taggedPER packFamilyLLVM) (packFamilyLLVMIncl x) ↔ OpenCTT.PER.Mem (OpenCTT.taggedPER packFamily) x) ∧
    (∀ (ℓ : Fin 2) (a : PackBehaviour), OpenCTT.Supports (packFamilyLLVM (Sum.inl ℓ)) a ↔ OpenCTT.Supports (packFamily ℓ) a) ∧
    (∀ (ℓ ℓ' : Fin 2) (p : (packFamily ℓ).Prog) (q : (packFamily ℓ').Prog), OpenCTT.Same (packFamilyLLVM (Sum.inl ℓ)) (packFamilyLLVM (Sum.inl ℓ')) p q ↔ OpenCTT.Same (packFamily ℓ) (packFamily ℓ') p q) := by
  refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact OpenCTT.taggedRel_extend_iff (L := packFamily)
      (E := fun _ : Fin 1 => llvmOpenModel) x y
  · intro x
    exact OpenCTT.taggedPER_mem_inclusion_iff (L := packFamily)
      (E := fun _ : Fin 1 => llvmOpenModel) x
  · intro ℓ a
    exact OpenCTT.supports_extend_inl_iff (L := packFamily)
      (E := fun _ : Fin 1 => llvmOpenModel) ℓ a
  · intro _ _ _ _
    exact Iff.rfl

theorem packFamilyLLVM_llvm_mem_iff :
    (OpenCTT.PER.Mem (OpenCTT.taggedPER packFamilyLLVM) ⟨Sum.inr 0, Zigolean.Lowering.Pack.emittedPack⟩ ↔ ∃ f : PackBehaviour, RealisesOn SpecTransport.Pack.llvmPackModel SpecTransport.Pack.PackDomain Zigolean.Lowering.Pack.emittedPack f) ∧ OpenCTT.PER.Mem (OpenCTT.taggedPER packFamilyLLVM) ⟨Sum.inr 0, Zigolean.Lowering.Pack.emittedPack⟩ := by
  have hiff := OpenCTT.taggedPER_mem_at_iff (L := packFamilyLLVM)
    (ℓ := Sum.inr (0 : Fin 1)) (p := Zigolean.Lowering.Pack.emittedPack)
  refine ⟨?_, ?_⟩
  · exact hiff
  · apply hiff.mpr
    exact ⟨fun x => packF x.val,
      (realises_iff_realisesOn llvmPackModel packSpec
        Zigolean.Lowering.Pack.emittedPack).mp llvmPack_realises⟩

theorem pack_three_language_relation :
    OpenCTT.Same SpecTransport.Pack.cOpenModel SpecTransport.Pack.zigOpenModel Sealean.C.Source.cPackProgram Zigolean.Theory.Source.packNonzeroCore ∧
    OpenCTT.Same SpecTransport.Pack.zigOpenModel SpecTransport.Pack.llvmOpenModel Zigolean.Theory.Source.packNonzeroCore Zigolean.Lowering.Pack.emittedPack ∧
    OpenCTT.Same SpecTransport.Pack.cOpenModel SpecTransport.Pack.llvmOpenModel Sealean.C.Source.cPackProgram Zigolean.Lowering.Pack.emittedPack ∧
    OpenCTT.taggedRel packFamilyLLVM ⟨Sum.inl 0, Sealean.C.Source.cPackProgram⟩ ⟨Sum.inr 0, Zigolean.Lowering.Pack.emittedPack⟩ := by
  have hcl : OpenCTT.Same cOpenModel llvmOpenModel
      Sealean.C.Source.cPackProgram Zigolean.Lowering.Pack.emittedPack :=
    OpenCTT.same_trans pack_c_zig_same pack_zig_llvm_same
  refine ⟨pack_c_zig_same, pack_zig_llvm_same, hcl, ?_⟩
  rcases hcl with ⟨a, ha, hb⟩
  exact ⟨a, ha, hb⟩

theorem llvm_no_copy_tagged_and_distinct :
    OpenCTT.PER.Mem (OpenCTT.taggedPER packFamilyLLVM) ⟨Sum.inr 0, SpecTransport.Pack.emittedNoCopy⟩ ∧
    ¬ OpenCTT.Same SpecTransport.Pack.llvmOpenModel SpecTransport.Pack.llvmOpenModel Zigolean.Lowering.Pack.emittedPack SpecTransport.Pack.emittedNoCopy ∧
    ¬ OpenCTT.taggedRel packFamilyLLVM ⟨Sum.inr 0, Zigolean.Lowering.Pack.emittedPack⟩ ⟨Sum.inr 0, SpecTransport.Pack.emittedNoCopy⟩ ∧
    ¬ OpenCTT.Same SpecTransport.Pack.cOpenModel SpecTransport.Pack.llvmOpenModel Sealean.C.Source.cPackProgram SpecTransport.Pack.emittedNoCopy ∧
    SpecTransport.Pack.packF ([7,0,9],[40,41,42,43]) ≠ SpecTransport.Pack.llvmNoCopyOutcome ([7,0,9],[40,41,42,43]) := by
  have hp0 : PackDomain ([7, 0, 9], [40, 41, 42, 43]) := packSpec_witness.1
  have hE : packF ([7, 0, 9], [40, 41, 42, 43]) ≠
      llvmNoCopyOutcome ([7, 0, 9], [40, 41, 42, 43]) := by
    decide
  have hcovL : ∀ x, PackDomain x → ∃ s, llvmPackModel.represent x s :=
    fun x hx => llvmPack_covers x hx
  have hcovC : ∀ x, PackDomain x → ∃ s, cPackModel.represent x s :=
    fun x hx => cPack_covers x hx
  have hpackLLVM : RealisesOn llvmPackModel PackDomain
      Zigolean.Lowering.Pack.emittedPack (fun x => packF x.val) :=
    (realises_iff_realisesOn llvmPackModel packSpec
      Zigolean.Lowering.Pack.emittedPack).mp llvmPack_realises
  have hnoLLVM : RealisesOn llvmPackModel PackDomain emittedNoCopy
      (fun x => llvmNoCopyOutcome x.val) :=
    (realises_iff_realisesOn llvmPackModel llvmNoCopySpec
      emittedNoCopy).mp llvmNoCopy_realises
  have hpackC : RealisesOn cPackModel PackDomain
      Sealean.C.Source.cPackProgram (fun x => packF x.val) :=
    (realises_iff_realisesOn cPackModel packSpec
      Sealean.C.Source.cPackProgram).mp cPack_realises
  have hmem : OpenCTT.PER.Mem (OpenCTT.taggedPER packFamilyLLVM)
      ⟨Sum.inr (0 : Fin 1), emittedNoCopy⟩ := by
    apply (OpenCTT.taggedPER_mem_at_iff (L := packFamilyLLVM)
      (ℓ := Sum.inr (0 : Fin 1)) (p := emittedNoCopy)).mpr
    exact ⟨fun x => llvmNoCopyOutcome x.val, hnoLLVM⟩
  have hneSame : ¬ OpenCTT.Same llvmOpenModel llvmOpenModel
      Zigolean.Lowering.Pack.emittedPack emittedNoCopy := by
    intro h
    rcases h with ⟨a, hpa, hna⟩
    have h1 : a = (fun x : {p : PackInput // PackDomain p} => packF x.val) :=
      realisesOn_unique llvmPackModel PackDomain
        Zigolean.Lowering.Pack.emittedPack hcovL llvmPack_returnsOfTotal hpa hpackLLVM
    have h2 : a = (fun x : {p : PackInput // PackDomain p} => llvmNoCopyOutcome x.val) :=
      realisesOn_unique llvmPackModel PackDomain emittedNoCopy hcovL
        llvmPack_returnsOfTotal hna hnoLLVM
    have heq : (fun x : {p : PackInput // PackDomain p} => packF x.val) =
        (fun x : {p : PackInput // PackDomain p} => llvmNoCopyOutcome x.val) :=
      h1.symm.trans h2
    exact hE (congrFun heq ⟨([7, 0, 9], [40, 41, 42, 43]), hp0⟩)
  have hneTag : ¬ OpenCTT.taggedRel packFamilyLLVM
      ⟨Sum.inr (0 : Fin 1), Zigolean.Lowering.Pack.emittedPack⟩
      ⟨Sum.inr (0 : Fin 1), emittedNoCopy⟩ := by
    intro h
    apply hneSame
    rcases h with ⟨a, hpa, hna⟩
    exact ⟨a, hpa, hna⟩
  have hneC : ¬ OpenCTT.Same cOpenModel llvmOpenModel
      Sealean.C.Source.cPackProgram emittedNoCopy := by
    intro h
    rcases h with ⟨a, hca, hna⟩
    have hc1 : a = (fun x : {p : PackInput // PackDomain p} => packF x.val) :=
      realisesOn_unique cPackModel PackDomain
        Sealean.C.Source.cPackProgram hcovC cPack_returnsOfTotal hca hpackC
    have hn2 : a = (fun x : {p : PackInput // PackDomain p} => llvmNoCopyOutcome x.val) :=
      realisesOn_unique llvmPackModel PackDomain emittedNoCopy hcovL
        llvmPack_returnsOfTotal hna hnoLLVM
    have heq : (fun x : {p : PackInput // PackDomain p} => packF x.val) =
        (fun x : {p : PackInput // PackDomain p} => llvmNoCopyOutcome x.val) :=
      hc1.symm.trans hn2
    exact hE (congrFun heq ⟨([7, 0, 9], [40, 41, 42, 43]), hp0⟩)
  exact ⟨hmem, hneSame, hneTag, hneC, hE⟩

end SpecTransport.Pack
