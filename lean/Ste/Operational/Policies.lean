import Ste.Operational.Basic
import Ste.Operational.ObservationSections

/-!
# Sufficient observations and policies
-/

namespace STE.Operational

open STE.Observation

variable {X : Type*} {A : Type*} {R : X → A → Prop}

/-- The class of a world under an observation. -/
def cell (P : Setoid X) (x : X) : Set X := {y | P.r x y}

/-- An observation is sufficient if every class admits a common action. -/
def Sufficient (R : X → A → Prop) (P : Setoid X) : Prop :=
  ∀ x, Face R (cell P x)

theorem cell_refines {P Q : Setoid X} (h : P ≤ Q) (x : X) :
    cell P x ⊆ cell Q x :=
  fun _ hy => h hy

theorem sufficient_refine {P Q : Setoid X} (h : P ≤ Q) (hQ : Sufficient R Q) :
    Sufficient R P :=
  fun x => face_down (hQ x) (cell_refines h x)

theorem policy_implies_sufficient {P : Setoid X} {f : X → A}
    (hvalid : ∀ x, R x (f x)) (hconstant : P ≤ Setoid.ker f) :
    Sufficient R P := by
  intro x
  apply face_iff.mpr
  refine ⟨f x, fun y hy => ?_⟩
  have hxy : f x = f y := hconstant hy
  rw [hxy]
  exact hvalid y

theorem sufficient_implies_policy {P : Setoid X} (h : Sufficient R P) :
    ∃ f : X → A, (∀ x, R x (f x)) ∧ P ≤ Setoid.ker f := by
  let action : {s : Set X // Face R s} → A := fun s => Classical.choose (face_iff.mp s.property)
  let feasibleCell : X → {s : Set X // Face R s} := fun x => ⟨cell P x, h x⟩
  refine ⟨action ∘ feasibleCell, ?_, ?_⟩
  · intro x
    exact Classical.choose_spec (face_iff.mp (h x)) x (P.refl x)
  · intro x y hxy
    apply congrArg action
    apply Subtype.ext
    ext z
    exact ⟨P.trans (P.symm hxy), P.trans hxy⟩

theorem sufficient_iff_policy (R : X → A → Prop) (P : Setoid X) :
    Sufficient R P ↔ ∃ f : X → A, (∀ x, R x (f x)) ∧ P ≤ Setoid.ker f :=
  ⟨sufficient_implies_policy, fun ⟨_, hvalid, hconstant⟩ =>
    policy_implies_sufficient hvalid hconstant⟩

theorem query_sufficient (q : X → A) (P : Setoid X) :
    Sufficient (fun x a => q x = a) P ↔ P ≤ Setoid.ker q := by
  rw [sufficient_iff_policy]
  constructor
  · rintro ⟨f, hf, hconstant⟩
    rwa [show f = q from funext fun x => (hf x).symm] at hconstant
  · exact fun h => ⟨q, fun _ => rfl, h⟩

theorem descend_surjection {B : Type*} {f : X → A} {g : X → B}
    (hg : Function.Surjective g) (h : Setoid.ker g ≤ Setoid.ker f) :
    ∃ k : B → A, f = k ∘ g := by
  refine ⟨fun b => f (Classical.choose (hg b)), funext fun x => ?_⟩
  exact h (Classical.choose_spec (hg (g x))).symm

theorem scope_sufficient {V : Type*} {B : V → Type*} (T : Set (∀ v, B v)) (U : Set V)
    (R : T → A → Prop) :
    Sufficient R (obs T U) ↔
      ∃ f : ↥(localSections T U) → A, ∀ x, R x (f (sectionMap T U x)) := by
  rw [sufficient_iff_policy, ← section_kernel]
  constructor
  · rintro ⟨f, hvalid, hconstant⟩
    obtain ⟨k, rfl⟩ := descend_surjection (section_surjective T U) hconstant
    exact ⟨k, hvalid⟩
  · rintro ⟨f, hf⟩
    exact ⟨f ∘ sectionMap T U, hf, fun _ _ hxy => congrArg f hxy⟩

end STE.Operational
