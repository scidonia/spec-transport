/-
Negative controls for the correspondence results: a zero-and-no-copy
operational fixture, a model that represents no state for a legal input,
a model with safety but no returning run, and domain-restricted function
equality.
-/

import SpecTransport.Core.Interface
import SpecTransport.Core.Correspondence
import SpecTransport.Pack.Spec

namespace SpecTransport.Tests
open SpecTransport.Pack

def noCopyOutcome (p : PackInput) : PackOutcome := (0, p.1, p.2)

def noCopyModel : LanguageModel PackInput PackOutcome PackInput Bool PackOutcome where
  TotalSafe := fun _ _ => True
  Returns := fun _ s o => o = noCopyOutcome s
  represent := fun x s => s = x
  decode := fun x s o y => s = x ∧ y = o
  decode_unique := by
    intro x s o y y' h1 h2
    exact h1.2.trans h2.2.symm

def noCopySpec : DirectedSpec PackInput PackOutcome :=
  { domain := PackDomain, fn := noCopyOutcome }

def unrepresentedModel : LanguageModel PackInput PackOutcome Unit Unit Unit where
  TotalSafe := fun _ _ => True
  Returns := fun _ _ _ => False
  represent := fun _ _ => False
  decode := fun _ _ _ y => y = (0, [], [])
  decode_unique := by
    intro x s o y y' h1 h2
    exact h1.trans h2.symm

def neverReturnsModel : LanguageModel Unit Bool Unit Unit Unit where
  TotalSafe := fun _ _ => True
  Returns := fun _ _ _ => False
  represent := fun _ _ => True
  decode := fun _ _ _ y => y = false
  decode_unique := by
    intro x s o y y' h1 h2
    exact h1.trans h2.symm

theorem no_copy_second_behaviour :
    SpecTransport.Tests.noCopyModel.Realises SpecTransport.Tests.noCopySpec false ∧
      SpecTransport.Tests.noCopyModel.Realises SpecTransport.Tests.noCopySpec true ∧
      Validated SpecTransport.Tests.noCopyModel SpecTransport.Tests.noCopyModel
        SpecTransport.Tests.noCopySpec false true := by
  have hreal : ∀ b : Bool,
      SpecTransport.Tests.noCopyModel.Realises SpecTransport.Tests.noCopySpec b := by
    intro b x s _ hr
    have hr' : s = x := hr
    subst s
    exact ⟨trivial, fun o ho => ⟨rfl, ho.symm⟩⟩
  exact ⟨hreal false, hreal true,
    validated_of_realises SpecTransport.Tests.noCopyModel
      SpecTransport.Tests.noCopyModel SpecTransport.Tests.noCopySpec
      (hreal false) (hreal true)⟩

theorem zero_no_copy_counterexample :
    Agree SpecTransport.Tests.noCopyModel SpecTransport.Tests.noCopyModel
        SpecTransport.Pack.PackDomain false true ∧
      (∀ b : Bool,
        RealisesOn SpecTransport.Tests.noCopyModel SpecTransport.Pack.PackDomain b
          (fun x : {p : SpecTransport.Pack.PackInput // SpecTransport.Pack.PackDomain p} =>
            SpecTransport.Tests.noCopyOutcome x.val)) ∧
      (∀ b : Bool,
        ¬ RealisesOn SpecTransport.Tests.noCopyModel SpecTransport.Pack.PackDomain b
          (fun x : {p : SpecTransport.Pack.PackInput // SpecTransport.Pack.PackDomain p} =>
            SpecTransport.Pack.packF x.val)) ∧
      SpecTransport.Pack.packF ([7,0,9],[40,41,42,43]) ≠
        SpecTransport.Tests.noCopyOutcome ([7,0,9],[40,41,42,43]) := by
  have hp : SpecTransport.Pack.PackDomain ([7,0,9],[40,41,42,43]) := by
    unfold SpecTransport.Pack.PackDomain
    decide
  have hneq : SpecTransport.Pack.packF ([7,0,9],[40,41,42,43]) ≠
      SpecTransport.Tests.noCopyOutcome ([7,0,9],[40,41,42,43]) := by
    unfold SpecTransport.Pack.packF SpecTransport.Pack.retained
      SpecTransport.Tests.noCopyOutcome
    decide
  refine ⟨?_, ?_, ?_, hneq⟩
  · intro x s₁ s₂ _ hr₁ hr₂
    have hs₁ : s₁ = x := hr₁
    have hs₂ : s₂ = x := hr₂
    refine ⟨trivial, trivial, ?_⟩
    intro o₁ o₂ ho₁ ho₂
    have h1 : o₁ = SpecTransport.Tests.noCopyOutcome s₁ := ho₁
    have h2 : o₂ = SpecTransport.Tests.noCopyOutcome s₂ := ho₂
    refine ⟨o₁, ⟨hs₁, rfl⟩, ⟨hs₂, ?_⟩⟩
    rw [h1, h2, hs₁, hs₂]
  · intro b x s hr
    have hs : s = x.val := hr
    refine ⟨trivial, ?_⟩
    intro o ho
    have ho' : o = SpecTransport.Tests.noCopyOutcome s := ho
    exact ⟨hs, by
      show SpecTransport.Tests.noCopyOutcome x.val = o
      rw [← hs]
      exact ho'.symm⟩
  · intro b h
    obtain ⟨_, hdec⟩ := h ⟨([7,0,9],[40,41,42,43]), hp⟩
      ([7,0,9],[40,41,42,43]) rfl
    have heq : SpecTransport.Pack.packF ([7,0,9],[40,41,42,43]) =
        SpecTransport.Tests.noCopyOutcome ([7,0,9],[40,41,42,43]) :=
      (hdec (SpecTransport.Tests.noCopyOutcome ([7,0,9],[40,41,42,43])) rfl).2
    exact hneq heq

theorem missing_middle_state_vacuity :
    SpecTransport.Pack.PackDomain ([],[]) ∧
      (∀ s : Unit, ¬ SpecTransport.Tests.unrepresentedModel.represent ([],[]) s) ∧
      ¬ SpecTransport.Tests.unrepresentedModel.Covers SpecTransport.Pack.packSpec ∧
      Agree SpecTransport.Tests.noCopyModel SpecTransport.Tests.unrepresentedModel
        SpecTransport.Pack.PackDomain false () ∧
      (∃ f g : {p : SpecTransport.Pack.PackInput // SpecTransport.Pack.PackDomain p} →
          SpecTransport.Pack.PackOutcome,
        f ≠ g ∧
          RealisesOn SpecTransport.Tests.unrepresentedModel
            SpecTransport.Pack.PackDomain () f ∧
          RealisesOn SpecTransport.Tests.unrepresentedModel
            SpecTransport.Pack.PackDomain () g) := by
  have hdom : SpecTransport.Pack.PackDomain ([],[]) := by
    unfold SpecTransport.Pack.PackDomain
    decide
  have hrep : ∀ s : Unit,
      ¬ SpecTransport.Tests.unrepresentedModel.represent ([],[]) s := by
    intro s h
    exact False.elim h
  refine ⟨hdom, hrep, ?_, ?_, ?_⟩
  · intro hcov
    obtain ⟨s, hs⟩ := hcov ([],[]) hdom
    exact hrep s hs
  · intro x s₁ s₂ _ _ hs₂
    exact False.elim hs₂
  · refine ⟨fun _ => (0, [], []), fun _ => (1, [], []), ?_, ?_, ?_⟩
    · intro h
      have hx : (0 : Nat) = 1 := by
        have hpoint := congrFun h ⟨([],[]), hdom⟩
        exact congrArg (fun t : SpecTransport.Pack.PackOutcome => t.1) hpoint
      exact absurd hx (by decide)
    · intro x s hr
      exact False.elim hr
    · intro x s hr
      exact False.elim hr

theorem safety_without_returns_uniqueness_failure :
    ¬ ReturnsOfTotal SpecTransport.Tests.neverReturnsModel ∧
      RealisesOn SpecTransport.Tests.neverReturnsModel (fun _ : Unit => True) ()
        (fun _ : {_x : Unit // True} => false) ∧
      RealisesOn SpecTransport.Tests.neverReturnsModel (fun _ : Unit => True) ()
        (fun _ : {_x : Unit // True} => true) ∧
      (fun _ : {_x : Unit // True} => false) ≠
        (fun _ : {_x : Unit // True} => true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨o, ho⟩ := h () () trivial
    exact False.elim ho
  · intro x s _
    exact ⟨trivial, fun o ho => False.elim ho⟩
  · intro x s _
    exact ⟨trivial, fun o ho => False.elim ho⟩
  · intro h
    have hx : false = true := congrFun h ⟨(), trivial⟩
    exact absurd hx (by decide)

theorem domain_restricted_equality_failure :
    let D : Bool → Prop := fun b => b = false;
    let f : Bool → Bool := fun b => b;
    let g : Bool → Bool := fun _ => false;
    (∀ x : {b : Bool // D b}, f x.val = g x.val) ∧ f ≠ g ∧
      (fun x : {b : Bool // D b} => f x.val) =
        (fun x : {b : Bool // D b} => g x.val) ∧
      ¬ (∀ f' g' : Bool → Bool,
        (∀ b : Bool, b = false → f' b = g' b) → f' = g') := by
  dsimp only
  have hfg : (fun b : Bool => b) ≠ (fun _ : Bool => false) := by
    intro h
    have hx : true = false := congrFun h true
    exact absurd hx (by decide)
  refine ⟨?_, hfg, ?_, ?_⟩
  · intro x
    exact x.2
  · funext x
    exact x.2
  · intro h
    have h1 := h (fun b : Bool => b) (fun _ : Bool => false)
      (by intro b hb; exact hb)
    have hx : true = false := congrFun h1 true
    exact absurd hx (by decide)

end SpecTransport.Tests
