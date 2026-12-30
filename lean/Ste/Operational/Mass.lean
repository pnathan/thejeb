import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace STE.Operational

variable {A : Type*} [Fintype A]

/-- Total mass of a rational vector on a finite carrier. -/
def mass : (A → ℚ) →ₗ[ℚ] ℚ where
  toFun f := ∑ a, f a
  map_add' f g := by simp [Finset.sum_add_distrib]
  map_smul' c f := by simp [Finset.mul_sum]

noncomputable def delta (a : A) : A → ℚ := by
  classical
  exact fun b => if b = a then 1 else 0

theorem mass_delta (a : A) : mass (delta a) = 1 := by
  classical
  simp [mass, delta]

def supported (S : Set A) : Submodule ℚ (A → ℚ) where
  carrier := {f | ∀ a, a ∉ S → f a = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg a ha
    simp [hf a ha, hg a ha]
  smul_mem' := by
    intro c f hf a ha
    simp [hf a ha]

omit [Fintype A] in
theorem delta_supported {S : Set A} {a : A} (ha : a ∈ S) : delta a ∈ supported S := by
  classical
  intro b hb
  have hba : b ≠ a := by
    intro h
    subst b
    exact hb ha
  simp [delta, hba]

omit [Fintype A] in
theorem support_mono {S T : Set A} (hST : S ⊆ T) : supported S ≤ supported T := by
  intro f hf a ha
  exact hf a (fun h => ha (hST h))

theorem mass_one_support (f : A → ℚ) (hf : mass f = 1) : ∃ a, f a ≠ 0 := by
  classical
  by_contra hnone
  have hz : f = 0 := funext fun a => by
    by_contra h
    exact hnone ⟨a, h⟩
  rw [hz] at hf
  simp [mass] at hf

omit [Fintype A] in
theorem support_inter {ι : Type*} (S : ι → Set A) (f : A → ℚ) :
    (∀ i, f ∈ supported (S i)) ↔ f ∈ supported (⋂ i, S i) := by
  classical
  constructor
  · intro h a ha
    by_contra hzero
    have hall : ∀ i, a ∈ S i := by
      intro i
      by_contra hi
      exact hzero (h i a hi)
    exact ha (Set.mem_iInter.mpr hall)
  · intro h i a ha
    apply h a
    intro hi
    exact ha (Set.mem_iInter.mp hi i)

theorem mass_one_iff (S : Set A) :
    (∃ f : A → ℚ, mass f = 1 ∧ f ∈ supported S) ↔ S.Nonempty := by
  constructor
  · rintro ⟨f, hf, hS⟩
    obtain ⟨a, hne⟩ := mass_one_support f hf
    by_contra hnonempty
    have ha' : a ∉ S := fun ha => hnonempty ⟨a, ha⟩
    exact hne (hS a ha')
  · rintro ⟨a, ha⟩
    exact ⟨delta a, mass_delta a, delta_supported ha⟩

end STE.Operational
