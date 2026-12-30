/-
Correspondence between language models over a directed specification:
totality of returns, realisation on the admitted domain carried by the
subtype, and the independent cross-run agreement relation.
-/

import SpecTransport.Core.Interface

namespace SpecTransport

def ReturnsOfTotal {X Y S M O : Type} (L : LanguageModel X Y S M O) : Prop :=
  ∀ m s, L.TotalSafe m s → ∃ o, L.Returns m s o

def RealisesOn {X Y S M O : Type} (L : LanguageModel X Y S M O) (D : X → Prop)
    (m : M) (f : {x : X // D x} → Y) : Prop :=
  ∀ (x : {x : X // D x}) (s : S), L.represent x.val s →
    L.TotalSafe m s ∧ ∀ o, L.Returns m s o → L.decode x.val s o (f x)

def Agree {X Y S₁ M₁ O₁ S₂ M₂ O₂ : Type}
    (L₁ : LanguageModel X Y S₁ M₁ O₁) (L₂ : LanguageModel X Y S₂ M₂ O₂)
    (D : X → Prop) (m₁ : M₁) (m₂ : M₂) : Prop :=
  ∀ x s₁ s₂, D x → L₁.represent x s₁ → L₂.represent x s₂ →
    L₁.TotalSafe m₁ s₁ ∧ L₂.TotalSafe m₂ s₂ ∧
      ∀ o₁ o₂, L₁.Returns m₁ s₁ o₁ → L₂.Returns m₂ s₂ o₂ →
        ∃ y : Y, L₁.Observes x s₁ y o₁ ∧ L₂.Observes x s₂ y o₂

theorem realises_iff_realisesOn {X Y S M O : Type}
    (L : LanguageModel X Y S M O) (spec : DirectedSpec X Y) (m : M) :
    L.Realises spec m ↔ RealisesOn L spec.domain m (fun x => spec.fn x.val) := by
  constructor
  · intro h x s hs
    exact h x.val s x.property hs
  · intro h x s hx hs
    exact h ⟨x, hx⟩ s hs

theorem agree_iff_validated {X Y S₁ M₁ O₁ S₂ M₂ O₂ : Type}
    (L₁ : LanguageModel X Y S₁ M₁ O₁) (L₂ : LanguageModel X Y S₂ M₂ O₂)
    (spec : DirectedSpec X Y) (m₁ : M₁) (m₂ : M₂) :
    Agree L₁ L₂ spec.domain m₁ m₂ ↔ Validated L₁ L₂ spec m₁ m₂ := by
  rfl

theorem agree_symm {X Y S₁ M₁ O₁ S₂ M₂ O₂ : Type}
    (L₁ : LanguageModel X Y S₁ M₁ O₁) (L₂ : LanguageModel X Y S₂ M₂ O₂)
    (D : X → Prop) {m₁ : M₁} {m₂ : M₂} (h : Agree L₁ L₂ D m₁ m₂) :
    Agree L₂ L₁ D m₂ m₁ := by
  intro x s₁ s₂ hD h₂rep h₁rep
  obtain ⟨hs₁, hs₂, hobs⟩ := h x s₂ s₁ hD h₁rep h₂rep
  refine ⟨hs₂, hs₁, ?_⟩
  intro o₁ o₂ hr₂ hr₁
  obtain ⟨y, hy₁, hy₂⟩ := hobs o₂ o₁ hr₁ hr₂
  exact ⟨y, hy₂, hy₁⟩

theorem realisesOn_unique {X Y S M O : Type}
    (L : LanguageModel X Y S M O) (D : X → Prop) (m : M)
    (hcov : ∀ x, D x → ∃ s, L.represent x s) (hret : ReturnsOfTotal L)
    {f g : {x : X // D x} → Y}
    (hf : RealisesOn L D m f) (hg : RealisesOn L D m g) : f = g := by
  funext x
  obtain ⟨s, hs⟩ := hcov x.val x.property
  have hx : L.TotalSafe m s := (hf x s hs).1
  obtain ⟨o, ho⟩ := hret m s hx
  exact L.decode_unique ((hf x s hs).2 o ho) ((hg x s hs).2 o ho)

theorem agree_of_realisesOn {X Y S₁ M₁ O₁ S₂ M₂ O₂ : Type}
    (L₁ : LanguageModel X Y S₁ M₁ O₁) (L₂ : LanguageModel X Y S₂ M₂ O₂)
    (D : X → Prop) {m₁ : M₁} {m₂ : M₂} {f : {x : X // D x} → Y}
    (h₁ : RealisesOn L₁ D m₁ f) (h₂ : RealisesOn L₂ D m₂ f) :
    Agree L₁ L₂ D m₁ m₂ := by
  intro x s₁ s₂ hD hr₁ hr₂
  have hx₁ := h₁ ⟨x, hD⟩ s₁ hr₁
  have hx₂ := h₂ ⟨x, hD⟩ s₂ hr₂
  refine ⟨hx₁.1, hx₂.1, ?_⟩
  intro o₁ o₂ hr₁' hr₂'
  exact ⟨f ⟨x, hD⟩, hx₁.2 o₁ hr₁', hx₂.2 o₂ hr₂'⟩

theorem exists_common_realisesOfAgree {X Y S₁ M₁ O₁ S₂ M₂ O₂ : Type}
    (L₁ : LanguageModel X Y S₁ M₁ O₁) (L₂ : LanguageModel X Y S₂ M₂ O₂)
    (D : X → Prop) {m₁ : M₁} {m₂ : M₂}
    (hcov₁ : ∀ x, D x → ∃ s, L₁.represent x s)
    (hcov₂ : ∀ x, D x → ∃ s, L₂.represent x s)
    (hret₁ : ReturnsOfTotal L₁) (hret₂ : ReturnsOfTotal L₂)
    (h : Agree L₁ L₂ D m₁ m₂) :
    ∃ f : {x : X // D x} → Y, RealisesOn L₁ D m₁ f ∧ RealisesOn L₂ D m₂ f := by
  let s₁ : {x : X // D x} → S₁ := fun x => Classical.choose (hcov₁ x.val x.property)
  have hs₁ : ∀ x, L₁.represent x.val (s₁ x) := fun x =>
    Classical.choose_spec (hcov₁ x.val x.property)
  let s₂ : {x : X // D x} → S₂ := fun x => Classical.choose (hcov₂ x.val x.property)
  have hs₂ : ∀ x, L₂.represent x.val (s₂ x) := fun x =>
    Classical.choose_spec (hcov₂ x.val x.property)
  have hsafe₁ : ∀ x, L₁.TotalSafe m₁ (s₁ x) := fun x =>
    (h x.val (s₁ x) (s₂ x) x.property (hs₁ x) (hs₂ x)).1
  have hsafe₂ : ∀ x, L₂.TotalSafe m₂ (s₂ x) := fun x =>
    (h x.val (s₁ x) (s₂ x) x.property (hs₁ x) (hs₂ x)).2.1
  let o₁ : {x : X // D x} → O₁ := fun x => Classical.choose (hret₁ m₁ (s₁ x) (hsafe₁ x))
  have ho₁ : ∀ x, L₁.Returns m₁ (s₁ x) (o₁ x) := fun x =>
    Classical.choose_spec (hret₁ m₁ (s₁ x) (hsafe₁ x))
  let o₂ : {x : X // D x} → O₂ := fun x => Classical.choose (hret₂ m₂ (s₂ x) (hsafe₂ x))
  have ho₂ : ∀ x, L₂.Returns m₂ (s₂ x) (o₂ x) := fun x =>
    Classical.choose_spec (hret₂ m₂ (s₂ x) (hsafe₂ x))
  have hcommon : ∀ x, ∃ y, L₁.Observes x.val (s₁ x) y (o₁ x) ∧
      L₂.Observes x.val (s₂ x) y (o₂ x) := fun x =>
    (h x.val (s₁ x) (s₂ x) x.property (hs₁ x) (hs₂ x)).2.2 (o₁ x) (o₂ x) (ho₁ x) (ho₂ x)
  let f : {x : X // D x} → Y := fun x => Classical.choose (hcommon x)
  have hf : ∀ x, L₁.Observes x.val (s₁ x) (f x) (o₁ x) ∧
      L₂.Observes x.val (s₂ x) (f x) (o₂ x) := fun x => Classical.choose_spec (hcommon x)
  refine ⟨f, ?_, ?_⟩
  · intro x s hs
    obtain ⟨hsafe, -, hobs⟩ := h x.val s (s₂ x) x.property hs (hs₂ x)
    refine ⟨hsafe, ?_⟩
    intro o ho
    obtain ⟨y, hy₁, hy₂⟩ := hobs o (o₂ x) ho (ho₂ x)
    have hy_eq : y = f x := L₂.decode_unique hy₂ (hf x).2
    exact hy_eq ▸ hy₁
  · intro x s hs
    obtain ⟨-, hsafe, hobs⟩ := h x.val (s₁ x) s x.property (hs₁ x) hs
    refine ⟨hsafe, ?_⟩
    intro o ho
    obtain ⟨y, hy₁, hy₂⟩ := hobs (o₁ x) o (ho₁ x) ho
    have hy_eq : y = f x := L₁.decode_unique hy₁ (hf x).1
    exact hy_eq ▸ hy₂

theorem common_realises_unique {X Y S₁ M₁ O₁ S₂ M₂ O₂ : Type}
    (L₁ : LanguageModel X Y S₁ M₁ O₁) (L₂ : LanguageModel X Y S₂ M₂ O₂)
    (D : X → Prop) {m₁ : M₁} {m₂ : M₂}
    (hcov₁ : ∀ x, D x → ∃ s, L₁.represent x s)
    (hret₁ : ReturnsOfTotal L₁) {f g : {x : X // D x} → Y}
    (hf₁ : RealisesOn L₁ D m₁ f) (hf₂ : RealisesOn L₂ D m₂ f)
    (hg₁ : RealisesOn L₁ D m₁ g) (hg₂ : RealisesOn L₂ D m₂ g) : f = g := by
  let _ := hf₂
  let _ := hg₂
  exact realisesOn_unique L₁ D m₁ hcov₁ hret₁ hf₁ hg₁

theorem agree_iff_exists_unique_common_realises {X Y S₁ M₁ O₁ S₂ M₂ O₂ : Type}
    (L₁ : LanguageModel X Y S₁ M₁ O₁) (L₂ : LanguageModel X Y S₂ M₂ O₂)
    (D : X → Prop) {m₁ : M₁} {m₂ : M₂}
    (hcov₁ : ∀ x, D x → ∃ s, L₁.represent x s)
    (hcov₂ : ∀ x, D x → ∃ s, L₂.represent x s)
    (hret₁ : ReturnsOfTotal L₁) (hret₂ : ReturnsOfTotal L₂) :
    Agree L₁ L₂ D m₁ m₂ ↔
      ∃ f : {x : X // D x} → Y,
        RealisesOn L₁ D m₁ f ∧ RealisesOn L₂ D m₂ f ∧
        ∀ g : {x : X // D x} → Y,
          RealisesOn L₁ D m₁ g ∧ RealisesOn L₂ D m₂ g → g = f := by
  constructor
  · intro h
    obtain ⟨f, hf₁, hf₂⟩ :=
      exists_common_realisesOfAgree L₁ L₂ D hcov₁ hcov₂ hret₁ hret₂ h
    refine ⟨f, hf₁, hf₂, ?_⟩
    intro g hg
    exact common_realises_unique L₁ L₂ D hcov₁ hret₁ hg.1 hg.2 hf₁ hf₂
  · intro h
    obtain ⟨f, hf₁, hf₂, -⟩ := h
    exact agree_of_realisesOn L₁ L₂ D hf₁ hf₂

theorem realisesOn_agree_iff {X Y S₁ M₁ O₁ S₂ M₂ O₂ : Type}
    (L₁ : LanguageModel X Y S₁ M₁ O₁) (L₂ : LanguageModel X Y S₂ M₂ O₂)
    (D : X → Prop) {m₁ : M₁} {m₂ : M₂} {f : {x : X // D x} → Y}
    (hf : RealisesOn L₁ D m₁ f) (hcov₁ : ∀ x, D x → ∃ s, L₁.represent x s)
    (hret₁ : ReturnsOfTotal L₁) :
    Agree L₁ L₂ D m₁ m₂ ↔ RealisesOn L₂ D m₂ f := by
  constructor
  · intro h x s₂ hs₂
    obtain ⟨s₁, hs₁⟩ := hcov₁ x.val x.property
    have hx₁ := hf x s₁ hs₁
    obtain ⟨o₁, ho₁⟩ := hret₁ m₁ s₁ hx₁.1
    obtain ⟨-, hsafe₂, hobs⟩ := h x.val s₁ s₂ x.property hs₁ hs₂
    refine ⟨hsafe₂, ?_⟩
    intro o₂ ho₂
    obtain ⟨y, hy₁, hy₂⟩ := hobs o₁ o₂ ho₁ ho₂
    have hy_eq : y = f x := L₁.decode_unique hy₁ (hx₁.2 o₁ ho₁)
    exact hy_eq ▸ hy₂
  · intro h₂
    exact agree_of_realisesOn L₁ L₂ D hf h₂

end SpecTransport
