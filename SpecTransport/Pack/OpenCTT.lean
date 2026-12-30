import SpecTransport.Pack.Spec
import SpecTransport.Pack.C
import SpecTransport.Pack.Zig
import SpecTransport.Core.Correspondence
import SpecTransport.Core.OpenCTTBridge
import OpenCTT.Core.Realisation
import OpenCTT.Core.Support

namespace SpecTransport.Pack

abbrev PackBehaviour := {p : PackInput // PackDomain p} → PackOutcome

def cOpenModel : OpenCTT.Model PackBehaviour :=
  openModelOf cPackModel PackDomain cPack_covers cPack_returnsOfTotal

def zigOpenModel : OpenCTT.Model PackBehaviour :=
  openModelOf zigPackModel PackDomain zigPack_covers zigPack_returnsOfTotal

def packFamily : Fin 2 → OpenCTT.Model PackBehaviour
  | 0 => cOpenModel
  | 1 => zigOpenModel

theorem pack_c_zig_agree :
    Agree SpecTransport.Pack.cPackModel SpecTransport.Pack.zigPackModel
      SpecTransport.Pack.PackDomain
      Sealean.C.Source.cPackProgram Zigolean.Theory.Source.packNonzeroCore := by
  exact agree_of_realisesOn cPackModel zigPackModel PackDomain
    ((realises_iff_realisesOn cPackModel packSpec Sealean.C.Source.cPackProgram).mp
      cPack_realises)
    ((realises_iff_realisesOn zigPackModel packSpec
      Zigolean.Theory.Source.packNonzeroCore).mp zig_control_realises)

theorem pack_c_zig_same :
    OpenCTT.Same SpecTransport.Pack.cOpenModel SpecTransport.Pack.zigOpenModel
      Sealean.C.Source.cPackProgram Zigolean.Theory.Source.packNonzeroCore := by
  exact (openCTT_same_iff_agree cPackModel zigPackModel PackDomain cPack_covers
    cPack_returnsOfTotal zigPack_covers zigPack_returnsOfTotal).mpr pack_c_zig_agree

theorem pack_taggedPER_c_mem_iff :
    OpenCTT.PER.Mem (OpenCTT.taggedPER SpecTransport.Pack.packFamily)
        ⟨0, Sealean.C.Source.cPackProgram⟩ ↔
      ∃ f : SpecTransport.Pack.PackBehaviour,
        SpecTransport.RealisesOn SpecTransport.Pack.cPackModel
          SpecTransport.Pack.PackDomain Sealean.C.Source.cPackProgram f := by
  rw [OpenCTT.taggedPER_mem_at_iff (L := packFamily) (ℓ := (0 : Fin 2))
    (p := Sealean.C.Source.cPackProgram)]
  rfl

theorem zig_realises_of_c_agree {q : Zigolean.Core.Func}
    (h : Agree SpecTransport.Pack.cPackModel SpecTransport.Pack.zigPackModel
      SpecTransport.Pack.PackDomain Sealean.C.Source.cPackProgram q) :
    SpecTransport.Pack.zigPackModel.Realises SpecTransport.Pack.packSpec q := by
  have hcov : ∀ x, PackDomain x → ∃ s, cPackModel.represent x s := by
    intro x hx
    exact cPack_covers x hx
  have hf : RealisesOn cPackModel PackDomain Sealean.C.Source.cPackProgram
      (fun x => packF x.val) :=
    (realises_iff_realisesOn cPackModel packSpec Sealean.C.Source.cPackProgram).mp
      cPack_realises
  have hz : RealisesOn zigPackModel PackDomain q (fun x => packF x.val) :=
    (realisesOn_agree_iff cPackModel zigPackModel PackDomain hf hcov
      cPack_returnsOfTotal).mp h
  exact (realises_iff_realisesOn zigPackModel packSpec q).mpr hz

end SpecTransport.Pack
