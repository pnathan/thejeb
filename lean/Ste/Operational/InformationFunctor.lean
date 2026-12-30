import Ste.Operational.InformationPullback
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Category.Preorder

/-! The budget coordinate runs backwards and the two scopes run forwards.
We use the product of the three thin categories. -/
noncomputable section
namespace STE.Operational.InformationPullback

open CategoryTheory STE.Observation STE.Operational.Incidence STE.Operational.Noise

abbrev Index (V : Type*) := ℕᵒᵈ × Set V × Set V

variable {I V : Type*} [Fintype I] {A : V → Type*} (E : I → (∀ v, A v) → Prop)

abbrev space (i : Index V) :=
  H1 (obs (feasible E i.1.ofDual) i.2.1) (obs (feasible E i.1.ofDual) i.2.2)

def transition {i j : Index V} (h : i ≤ j) : space E i →ₗ[ℚ] space E j :=
  (noise_pull_H1 E (show j.1.ofDual ≤ i.1.ofDual from h.1) j.2.1 j.2.2).comp
    (scope_pull_H1 (feasible E i.1.ofDual) h.2.1 h.2.2)

theorem transition_id (i : Index V) :
    transition E (le_refl i) = LinearMap.id := by
  unfold transition
  rw [scope_pull_id, noise_pull_id]
  rfl

theorem transition_comp {i j k : Index V} (f : i ≤ j) (g : j ≤ k) :
    transition E (f.trans g) = (transition E g).comp (transition E f) := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    unfold transition noise_pull_H1 scope_pull_H1
    simp only [LinearMap.comp_apply, pull_H1_apply]
    apply congrArg Submodule.Quotient.mk
    funext e
    induction e using Quotient.ind with | _ x => rfl

def index_functor : Index V ⥤ ModuleCat ℚ where
  obj i := ModuleCat.of ℚ (space E i)
  map f := ModuleCat.ofHom (transition E ⟨f.1.le, f.2.1.le, f.2.2.le⟩)
  map_id i := ModuleCat.hom_ext (transition_id E i)
  map_comp f g := ModuleCat.hom_ext (transition_comp E ⟨f.1.le, f.2.1.le, f.2.2.le⟩ ⟨g.1.le, g.2.1.le, g.2.2.le⟩)

end STE.Operational.InformationPullback
