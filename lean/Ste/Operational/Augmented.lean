import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.Pi
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

namespace STE.Operational

/-- A downward closed family of finite faces, containing the empty face. -/
structure family (V : Type*) [LinearOrder V] where
  contains : Finset V → Prop
  empty_mem : contains ∅
  downward : ∀ ⦃s t : Finset V⦄, t ⊆ s → contains s → contains t

/-- Faces with exactly `r` vertices. Arity zero is the augmentation coordinate. -/
abbrev face {V : Type*} [LinearOrder V] (D : family V) (r : ℕ) :=
  {s : Finset V // s.card = r ∧ D.contains s}

abbrev C {V : Type*} [LinearOrder V] (D : family V) (r : ℕ) := face D r → ℚ

/-- Number of members of `s` strictly below `v`. -/
noncomputable def slot {V : Type*} [LinearOrder V] (s : Finset V) (v : V) : ℕ :=
  (s.filter fun w => w < v).card

theorem slot_erase_above {V : Type*} [LinearOrder V] (s : Finset V) {v w : V}
    (hvw : v < w) : slot (s.erase w) v = slot s v := by
  classical
  simp only [slot, Finset.filter_erase]
  by_cases hw : w ∈ s.filter (fun x => x < v)
  · simp only [Finset.mem_filter] at hw
    exact False.elim (lt_asymm hvw hw.2)
  · simp [hw]

theorem slot_erase_low {V : Type*} [LinearOrder V] (s : Finset V) {u v : V}
    (hu : u ∈ s) (huv : u < v) :
    slot (s.erase u) v + 1 = slot s v := by
  classical
  simp only [slot, Finset.filter_erase]
  have hmem : u ∈ s.filter (fun x => x < v) := Finset.mem_filter.mpr ⟨hu, huv⟩
  simpa [hmem] using Finset.card_erase_add_one hmem

/-- Delete a vertex from a face and retain the induced family proof. -/
def erase_face {V : Type*} [LinearOrder V] {D : family V} {r : ℕ}
    (s : face D (r + 1)) (v : {x // x ∈ s.1}) : face D r := by
  classical
  refine ⟨s.1.erase v.1, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem v.2, s.2.1]
    simp
  · exact D.downward (Finset.erase_subset _ _) s.2.2

/-- Alternating deletion coboundary, with the augmentation in arity zero. -/
noncomputable def coboundary {V : Type*} [LinearOrder V] (D : family V) (r : ℕ) :
    C D r →ₗ[ℚ] C D (r + 1) where
  toFun f t := (Finset.univ : Finset {x // x ∈ t.1}).sum fun v =>
    (-1 : ℚ) ^ slot t.1 v.1 * f (erase_face t v)
  map_add' f g := by
    funext t
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

variable {V : Type*} [LinearOrder V] {D : family V} {r : ℕ}

theorem coboundary_zero_value (f : C D 0) (v : face D 1) :
    coboundary D 0 f v = f ⟨∅, by simp, D.empty_mem⟩ := by
  obtain ⟨s, hs, hd⟩ := v
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs
  let i : {x // x ∈ ({a} : Finset V)} := ⟨a, by simp⟩
  simp only [coboundary, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · have ht : ({a} : Finset V).filter (fun x => x < a) = ∅ := by ext; simp; aesop
    simp [slot, i, erase_face, ht]
  · intro j _ h
    exact (h (Subtype.ext (Finset.mem_singleton.mp j.property))).elim
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem sign_swap (s : Finset V) {u v : V} (hu : u ∈ s) (hv : v ∈ s) (hne : u ≠ v) :
    (-1 : ℚ) ^ slot s u * (-1) ^ slot (s.erase u) v =
      -((-1) ^ slot s v * (-1) ^ slot (s.erase v) u) := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [slot_erase_above s h, ← slot_erase_low s hu h, pow_succ]
    ring
  · rw [slot_erase_above s h, ← slot_erase_low s hv h, pow_succ]
    ring

noncomputable section

/-- The two successive choices of a vertex in a double deletion. -/
abbrev Deletions (s : Finset V) :=
  Σ u : {x // x ∈ s}, {y // y ∈ s.erase u.1}

def swap_pairs (s : Finset V) : Deletions s ≃ Deletions s :=
  let flip : Deletions s → Deletions s := fun ⟨u, v⟩ =>
    ⟨⟨v.val, (Finset.mem_erase.mp v.property).2⟩,
      ⟨u.val, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp v.property).1.symm, u.property⟩⟩⟩
  ⟨flip, flip, fun _ => rfl, fun _ => rfl⟩

def doubleTerm (f : C D r) (s : face D (r + 2)) (p : Deletions s.val) : ℚ :=
  ((-1 : ℚ) ^ slot s.val p.1.val * (-1) ^ slot (s.val.erase p.1.val) p.2.val) *
    f (erase_face (erase_face s p.1) p.2)

theorem double_sum (f : C D r) (s : face D (r + 2)) :
    coboundary D (r + 1) (coboundary D r f) s = ∑ p, doubleTerm f s p := by
  rw [Fintype.sum_sigma]
  simp only [coboundary, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum,
    doubleTerm, mul_assoc, erase_face]

theorem doubleTerm_swap (f : C D r) (s : face D (r + 2)) (p : Deletions s.val) :
    doubleTerm f s (swap_pairs s.val p) = -doubleTerm f s p := by
  have h := Finset.mem_erase.mp p.2.property
  have eq : erase_face (erase_face s (swap_pairs s.val p).1) (swap_pairs s.val p).2 =
      erase_face (erase_face s p.1) p.2 := Subtype.ext Finset.erase_right_comm
  unfold doubleTerm
  rw [eq, ← neg_mul, ← sign_swap s.val h.2 p.1.property h.1]
  rfl

theorem square_zero (f : C D r) :
    coboundary D (r + 1) (coboundary D r f) = 0 := by
  funext s
  rw [double_sum, Pi.zero_apply]
  have h := (swap_pairs s.val).sum_comp (doubleTerm f s)
  simp only [doubleTerm_swap, Finset.sum_neg_distrib] at h
  exact neg_eq_self.mp h

def toCycles (D : family V) (r : ℕ) :
    C D r →ₗ[ℚ] LinearMap.ker (coboundary D (r + 1)) :=
  (coboundary D r).codRestrict _ (fun f => LinearMap.mem_ker.mpr (square_zero f))

/-- Reduced cohomology in degree r, computed on faces of arity r+1. -/
abbrev cohomology (D : family V) (r : ℕ) :=
  (LinearMap.ker (coboundary D (r + 1))) ⧸ LinearMap.range (toCycles D r)

variable {E F : family V}

def Included (D E : family V) : Prop := ∀ s, D.contains s → E.contains s

def restriction (h : Included D E) (r : ℕ) : C E r →ₗ[ℚ] C D r where
  toFun f s := f ⟨s.val, s.property.1, h _ s.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem naturality (h : Included D E) (f : C E r) :
    restriction h (r + 1) (coboundary E r f) = coboundary D r (restriction h r f) :=
  rfl

def restrictCycles (h : Included D E) (r : ℕ) :
    LinearMap.ker (coboundary E r) →ₗ[ℚ] LinearMap.ker (coboundary D r) where
  toFun f := ⟨restriction h r f.val, LinearMap.mem_ker.mpr (by
    rw [← naturality, LinearMap.mem_ker.mp f.property, map_zero])⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem map_boundaries (h : Included D E) (r : ℕ) :
    LinearMap.range (toCycles E r) ≤
      (LinearMap.range (toCycles D r)).comap (restrictCycles h (r + 1)) := by
  rintro _ ⟨f, rfl⟩
  exact ⟨restriction h r f, rfl⟩

def quotient_restrict (h : Included D E) (r : ℕ) :
    cohomology E r →ₗ[ℚ] cohomology D r :=
  Submodule.mapQ _ _ _ (map_boundaries h r)

theorem restrict_id (x : cohomology D r) :
    quotient_restrict (D := D) (E := D) (fun _ h => h) r x = x := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem restrict_comp (h : Included D E) (k : Included E F) (x : cohomology F r) :
    quotient_restrict h r (quotient_restrict k r x) =
      quotient_restrict (D := D) (E := F) (fun s hs => k s (h s hs)) r x := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

end
end STE.Operational
