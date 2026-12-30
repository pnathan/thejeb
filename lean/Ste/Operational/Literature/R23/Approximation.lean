import Ste.HyperFrame
import Ste.Operational.Policies
import Mathlib.Topology.Closure

/-! Pawlak (1982), §§2.1–2.2. We use all unions of equivalence classes.
On a finite quotient, this agrees with taking finite unions. -/
namespace STE.Operational.R23

variable {X A : Type*} (P Q : Setoid X)

def lower (S : Set X) : Set X := {x | cell P x ⊆ S}
def upper (S : Set X) : Set X := {x | ∃ y, P.r x y ∧ y ∈ S}

@[reducible] def partitionTopology : TopologicalSpace X where
  IsOpen S := ∀ x ∈ S, cell P x ⊆ S
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter := fun _ _ h k x hx y hy => ⟨h x hx.1 hy, k x hx.2 hy⟩
  isOpen_sUnion := by
    intro F h x hx y hy
    obtain ⟨s,hs,hx⟩ := hx
    exact ⟨s,hs,h s hs x hx hy⟩

theorem lower_interior (S : Set X) :
    lower P S = @interior X (partitionTopology P) S := by
  letI := partitionTopology P
  have ho : IsOpen (lower P S) := by
    change ∀ x ∈ lower P S, cell P x ⊆ lower P S
    exact fun _ hx _ hy _ hz => hx (P.trans' hy hz)
  have hi : IsOpen (interior S) := isOpen_interior
  change ∀ x ∈ interior S, cell P x ⊆ interior S at hi
  exact Set.Subset.antisymm
    (interior_maximal (fun x hx => hx (P.refl x)) ho)
    (fun x hx => Set.Subset.trans (hi x hx) interior_subset)

theorem upper_closure (S : Set X) :
    upper P S = @closure X (partitionTopology P) S := by
  letI := partitionTopology P
  change upper P S = closure S
  rw [closure_eq_compl_interior_compl, ← lower_interior P]
  ext x
  simp only [upper, lower, Set.mem_compl_iff, Set.mem_setOf_eq, Set.subset_def,
    cell, not_forall, not_not, exists_prop]

theorem refinement_iff :
    P ≤ Q ↔ ∀ S, lower Q S ⊆ lower P S := by
  constructor
  · exact fun h _ x hx => Set.Subset.trans (cell_refines h x) hx
  · intro h x y hxy
    exact (show cell P x ⊆ cell Q x from h (cell Q x)
      (show x ∈ lower Q (cell Q x) from Set.Subset.rfl)) hxy

theorem lower_action (R : X → A → Prop) (a : A) (x : X) :
    x ∈ lower P {y | R y a} ↔ a ∈ answers R (cell P x) :=
  mem_answers.symm

theorem sufficient_iff_cover (R : X → A → Prop) :
    Sufficient R P ↔ (⋃ a, lower P {y | R y a}) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  simp only [Sufficient, Face, Set.Nonempty, Set.mem_iUnion, lower_action]

def signature {I : Type*} (S : I → Set X) : Setoid X :=
  ⟨STE.Indisc S, STE.indisc_equivalence S⟩

theorem feasible_exact {I : Type*} (S : I → Set X) (J : Set I) :
    lower (signature S) (STE.partialFeasibilitySet S J) = STE.partialFeasibilitySet S J ∧
    upper (signature S) (STE.partialFeasibilitySet S J) = STE.partialFeasibilitySet S J := by
  constructor
  · ext x
    exact ⟨fun h => h ((signature S).refl x),
      fun hx _ hy => (STE.indisc_mem_iff S hy J).mp hx⟩
  · ext x
    exact ⟨fun ⟨_, hy, h⟩ => (STE.indisc_mem_iff S hy J).mpr h,
      fun hx => ⟨x, (signature S).refl x, hx⟩⟩

end STE.Operational.R23
