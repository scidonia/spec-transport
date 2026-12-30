import SpecTransport.Core.Correspondence
import OpenCTT.Core.Realisation
import OpenCTT.Core.Support

namespace SpecTransport

abbrev Behaviour (X Y : Type) (D : X → Prop) : Type := {x : X // D x} → Y

def openModelOf {X Y S M O : Type} (L : LanguageModel X Y S M O) (D : X → Prop)
    (hcov : ∀ x, D x → ∃ s, L.represent x s) (hret : ReturnsOfTotal L) :
    OpenCTT.Model (Behaviour X Y D) where
  Prog := M
  realises := RealisesOn L D
  unique := fun {p f g} hf hg =>
    realisesOn_unique L D p hcov hret (f := f) (g := g) hf hg

theorem openCTT_same_iff_agree {X Y S₁ M₁ O₁ S₂ M₂ O₂ : Type}
    (L₁ : LanguageModel X Y S₁ M₁ O₁) (L₂ : LanguageModel X Y S₂ M₂ O₂)
    (D : X → Prop) (hcov₁ : ∀ x, D x → ∃ s, L₁.represent x s)
    (hret₁ : ReturnsOfTotal L₁) (hcov₂ : ∀ x, D x → ∃ s, L₂.represent x s)
    (hret₂ : ReturnsOfTotal L₂) {p : M₁} {q : M₂} :
    OpenCTT.Same (openModelOf L₁ D hcov₁ hret₁)
      (openModelOf L₂ D hcov₂ hret₂) p q ↔
    Agree L₁ L₂ D p q := by
  constructor
  · rintro ⟨f, hf₁, hf₂⟩
    exact agree_of_realisesOn L₁ L₂ D hf₁ hf₂
  · intro h
    obtain ⟨f, hf₁, hf₂⟩ :=
      exists_common_realisesOfAgree L₁ L₂ D hcov₁ hcov₂ hret₁ hret₂ h
    exact ⟨f, hf₁, hf₂⟩

theorem openCTT_same_iff_validated {X Y S₁ M₁ O₁ S₂ M₂ O₂ : Type}
    (L₁ : LanguageModel X Y S₁ M₁ O₁) (L₂ : LanguageModel X Y S₂ M₂ O₂)
    (spec : DirectedSpec X Y) (hcov₁ : ∀ x, spec.domain x → ∃ s, L₁.represent x s)
    (hret₁ : ReturnsOfTotal L₁) (hcov₂ : ∀ x, spec.domain x → ∃ s, L₂.represent x s)
    (hret₂ : ReturnsOfTotal L₂) {p : M₁} {q : M₂} :
    OpenCTT.Same (openModelOf L₁ spec.domain hcov₁ hret₁)
      (openModelOf L₂ spec.domain hcov₂ hret₂) p q ↔
    Validated L₁ L₂ spec p q := by
  exact (openCTT_same_iff_agree L₁ L₂ spec.domain hcov₁ hret₁ hcov₂ hret₂ (p := p) (q := q)).trans
    (agree_iff_validated L₁ L₂ spec p q)

theorem agree_trans {X Y S₁ M₁ O₁ S₂ M₂ O₂ S₃ M₃ O₃ : Type}
    (L₁ : LanguageModel X Y S₁ M₁ O₁) (L₂ : LanguageModel X Y S₂ M₂ O₂)
    (L₃ : LanguageModel X Y S₃ M₃ O₃) (D : X → Prop)
    (hcov₁ : ∀ x, D x → ∃ s, L₁.represent x s) (hret₁ : ReturnsOfTotal L₁)
    (hcov₂ : ∀ x, D x → ∃ s, L₂.represent x s) (hret₂ : ReturnsOfTotal L₂)
    (hcov₃ : ∀ x, D x → ∃ s, L₃.represent x s) (hret₃ : ReturnsOfTotal L₃)
    {m₁ : M₁} {m₂ : M₂} {m₃ : M₃}
    (h₁₂ : Agree L₁ L₂ D m₁ m₂) (h₂₃ : Agree L₂ L₃ D m₂ m₃) :
    Agree L₁ L₃ D m₁ m₃ := by
  have h₁₂' : OpenCTT.Same (openModelOf L₁ D hcov₁ hret₁) (openModelOf L₂ D hcov₂ hret₂) m₁ m₂ :=
    (openCTT_same_iff_agree L₁ L₂ D hcov₁ hret₁ hcov₂ hret₂ (p := m₁) (q := m₂)).mpr h₁₂
  have h₂₃' : OpenCTT.Same (openModelOf L₂ D hcov₂ hret₂) (openModelOf L₃ D hcov₃ hret₃) m₂ m₃ :=
    (openCTT_same_iff_agree L₂ L₃ D hcov₂ hret₂ hcov₃ hret₃ (p := m₂) (q := m₃)).mpr h₂₃
  exact (openCTT_same_iff_agree L₁ L₃ D hcov₁ hret₁ hcov₃ hret₃ (p := m₁) (q := m₃)).mp
    (OpenCTT.same_trans h₁₂' h₂₃')

theorem openCTT_supports_iff {X Y S M O : Type} (L : LanguageModel X Y S M O)
    (D : X → Prop) (hcov : ∀ x, D x → ∃ s, L.represent x s)
    (hret : ReturnsOfTotal L) (f : Behaviour X Y D) :
    OpenCTT.Supports (openModelOf L D hcov hret) f ↔
      ∃ m : M, RealisesOn L D m f := by
  rfl

theorem openCTT_shared_behaviour_absent_in_zig :
    OpenCTT.Same OpenCTT.KeepClear.cModel OpenCTT.KeepClear.llvmModel
        OpenCTT.KeepClear.Behaviour.clear OpenCTT.KeepClear.Behaviour.clear ∧
    (¬ ∃ q : OpenCTT.KeepClear.zigModel.Prog,
      OpenCTT.Same OpenCTT.KeepClear.cModel OpenCTT.KeepClear.zigModel
          OpenCTT.KeepClear.Behaviour.clear q ∧
      OpenCTT.Same OpenCTT.KeepClear.zigModel OpenCTT.KeepClear.llvmModel q
          OpenCTT.KeepClear.Behaviour.clear) ∧
    (∀ (p : OpenCTT.KeepClear.cModel.Prog)
        (q : OpenCTT.KeepClear.zigModel.Prog)
        (r : OpenCTT.KeepClear.llvmModel.Prog),
      OpenCTT.Same OpenCTT.KeepClear.cModel OpenCTT.KeepClear.zigModel p q →
      OpenCTT.Same OpenCTT.KeepClear.zigModel OpenCTT.KeepClear.llvmModel q r →
      OpenCTT.Same OpenCTT.KeepClear.cModel OpenCTT.KeepClear.llvmModel p r) ∧
    (¬ ∀ (p : OpenCTT.KeepClear.cModel.Prog)
        (r : OpenCTT.KeepClear.llvmModel.Prog),
      OpenCTT.SameComp OpenCTT.KeepClear.cModel OpenCTT.KeepClear.zigModel
          OpenCTT.KeepClear.llvmModel p r ↔
      OpenCTT.Same OpenCTT.KeepClear.cModel OpenCTT.KeepClear.llvmModel p r) := by
  exact ⟨OpenCTT.KeepClear.clear_endpoints_same,
    OpenCTT.KeepClear.no_zig_witness_for_clear,
    OpenCTT.KeepClear.completed_triangles_commute,
    OpenCTT.KeepClear.zig_factorisation_fails⟩

end SpecTransport
