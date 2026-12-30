/-
Shared vocabulary for a directed specification between abstract inputs and
public outcomes, the language models that observe it, and cross-run
validation.
-/

namespace SpecTransport

structure DirectedSpec (X Y : Type) where
  domain : X → Prop
  fn : X → Y

structure LanguageModel (X Y S M O : Type) where
  TotalSafe : M → S → Prop
  Returns : M → S → O → Prop
  represent : X → S → Prop
  decode : X → S → O → Y → Prop
  decode_unique : ∀ {x s o y y'}, decode x s o y → decode x s o y' → y = y'

def LanguageModel.Observes (L : LanguageModel X Y S M O) (x : X) (s : S) (y : Y) (o : O) : Prop :=
  L.decode x s o y

def LanguageModel.Realises (L : LanguageModel X Y S M O) (spec : DirectedSpec X Y) (m : M) : Prop :=
  ∀ x s, spec.domain x → L.represent x s →
    L.TotalSafe m s ∧ ∀ o, L.Returns m s o → L.decode x s o (spec.fn x)

def LanguageModel.Covers (L : LanguageModel X Y S M O) (spec : DirectedSpec X Y) : Prop :=
  ∀ x, spec.domain x → ∃ s, L.represent x s

/-- The independent cross-run conclusion: for every admitted related pair of
starts both executions are safe and total, and every pair of returning runs
decodes to a common public result. Frames are inside `decode` because `decode`
receives the initial state `s` and fails when the frame or public decoding is
violated. -/
def Validated {X Y S₁ M₁ O₁ S₂ M₂ O₂ : Type}
    (L₁ : LanguageModel X Y S₁ M₁ O₁) (L₂ : LanguageModel X Y S₂ M₂ O₂)
    (spec : DirectedSpec X Y) (m₁ : M₁) (m₂ : M₂) : Prop :=
  ∀ x s₁ s₂, spec.domain x → L₁.represent x s₁ → L₂.represent x s₂ →
    L₁.TotalSafe m₁ s₁ ∧ L₂.TotalSafe m₂ s₂ ∧
      ∀ o₁ o₂, L₁.Returns m₁ s₁ o₁ → L₂.Returns m₂ s₂ o₂ →
        ∃ y : Y, L₁.Observes x s₁ y o₁ ∧ L₂.Observes x s₂ y o₂

theorem LanguageModel.observes_unique {X Y S M O : Type} (L : LanguageModel X Y S M O)
    {x : X} {s : S} {y y' : Y} {o : O}
    (h1 : L.Observes x s y o) (h2 : L.Observes x s y' o) : y = y' := by
  exact L.decode_unique h1 h2

theorem validated_of_realises {X Y S₁ M₁ O₁ S₂ M₂ O₂ : Type}
    (L₁ : LanguageModel X Y S₁ M₁ O₁) (L₂ : LanguageModel X Y S₂ M₂ O₂)
    (spec : DirectedSpec X Y) {m₁ : M₁} {m₂ : M₂}
    (h₁ : L₁.Realises spec m₁) (h₂ : L₂.Realises spec m₂) :
    Validated L₁ L₂ spec m₁ m₂ := by
  intro x s₁ s₂ hx hr₁ hr₂
  obtain ⟨hs₁, ho₁⟩ := h₁ x s₁ hx hr₁
  obtain ⟨hs₂, ho₂⟩ := h₂ x s₂ hx hr₂
  refine ⟨hs₁, hs₂, ?_⟩
  intro o₁ o₂ hr₁ hr₂
  exact ⟨spec.fn x, ho₁ o₁ hr₁, ho₂ o₂ hr₂⟩

end SpecTransport
