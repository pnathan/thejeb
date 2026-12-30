import Ste.Operational.Literature.R02.Observations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite information on a fixed probability space

Entropy is measured in nats. Work on the support of the law. Strict positivity
lets us translate almost-sure statements to pointwise statements on this carrier.
All sums count worlds with their probabilities, including repeated observations.
-/

noncomputable section
namespace STE.Operational.Shannon

open scoped Classical
open Finset

structure Law (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ x, 0 < w x
  total : ∑ x, w x = 1

namespace Law

variable {Ω : Type*} [Fintype Ω] (μ : Law Ω) (P Q : Setoid Ω)

def block (P : Setoid Ω) (x : Ω) := univ.filter (P.r x)
def mass (P : Setoid Ω) (x : Ω) := ∑ y ∈ block P x, μ.w y

@[simp] theorem mem_block {x y : Ω} : y ∈ block P x ↔ P.r x y := by
  simp [block]

theorem mass_pos (x : Ω) : 0 < μ.mass P x :=
  sum_pos (fun y _ => μ.pos y) ⟨x, (mem_block _).mpr (P.refl x)⟩

theorem mass_const {x y : Ω} (h : P.r x y) : μ.mass P x = μ.mass P y := by
  have e : block P x = block P y := by
    ext z
    rw [mem_block, mem_block]
    exact ⟨P.trans' (P.symm' h), P.trans' h⟩
  unfold mass
  rw [e]

theorem mass_mono (h : P ≤ Q) (x : Ω) : μ.mass P x ≤ μ.mass Q x :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ hx => (mem_block _).mpr (h ((mem_block _).mp hx))) (fun y _ _ => (μ.pos y).le)

theorem mass_strict (h : P ≤ Q) {x y : Ω} (hy : Q.r x y) (hn : ¬ P.r x y) :
    μ.mass P x < μ.mass Q x := by
  unfold mass block
  rw [sum_filter, sum_filter]
  apply sum_lt_sum
  · intro z _
    split_ifs with hp hq
    · exact le_rfl
    · exact (hq (h hp)).elim
    · exact (μ.pos z).le
    · exact le_rfl
  · exact ⟨y, mem_univ _, by simp [hy, hn, μ.pos]⟩

/-- The mean surprisal of the observed block. -/
def H (P : Setoid Ω) : ℝ := -∑ x, μ.w x * Real.log (μ.mass P x)

/-- Conditional entropy of Q given P, computed from conditional probabilities. -/
def cond (P Q : Setoid Ω) : ℝ :=
  -∑ x, μ.w x * Real.log (μ.mass (P ⊓ Q) x / μ.mass P x)

theorem chain_rule : μ.H (P ⊓ Q) = μ.H P + μ.cond P Q := by
  simp only [H, cond, Real.log_div (μ.mass_pos _ _).ne' (μ.mass_pos _ _).ne',
    mul_sub, sum_sub_distrib]
  ring

theorem H_top : μ.H ⊤ = 0 := by
  have h (x : Ω) : μ.mass ⊤ x = 1 := by
    simpa [mass, block, Setoid.eq_top_iff.mp (rfl : (⊤ : Setoid Ω) = ⊤)] using μ.total
  simp [H, h]

theorem H_antitone : Antitone μ.H := by
  intro S T h
  apply neg_le_neg
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (Real.log_le_log (μ.mass_pos _ _) (μ.mass_mono S T h x)) (μ.pos x).le

theorem H_strict : StrictAnti μ.H := by
  intro S T h
  obtain ⟨x,y,ht,hs⟩ : ∃ x y, T.r x y ∧ ¬ S.r x y := by
    by_contra! hn
    exact h.not_ge (fun x y hxy => hn x y hxy)
  apply neg_lt_neg
  apply sum_lt_sum
  · exact fun z _ => mul_le_mul_of_nonneg_left
      (Real.log_le_log (μ.mass_pos _ _) (μ.mass_mono S T h.le z)) (μ.pos z).le
  exact ⟨x, mem_univ _, mul_lt_mul_of_pos_left
    (Real.log_lt_log (μ.mass_pos _ _) (μ.mass_strict S T h.le ht hs)) (μ.pos x)⟩

theorem H_nonneg : 0 ≤ μ.H P := μ.H_top ▸ μ.H_antitone (show P ≤ ⊤ from le_top)

theorem cond_nonneg : 0 ≤ μ.cond P Q := by
  linarith [μ.chain_rule P Q, μ.H_antitone (show P ⊓ Q ≤ P from inf_le_left)]

theorem cond_zero_iff : μ.cond P Q = 0 ↔ P ≤ Q := by
  constructor
  · intro h
    by_contra hne
    have hs := μ.H_strict (lt_of_le_of_ne (show P ⊓ Q ≤ P from inf_le_left)
      (fun he => hne (inf_eq_left.mp he)))
    linarith [μ.chain_rule P Q]
  · intro h
    have he := μ.chain_rule P Q
    rw [inf_eq_left.mpr h] at he
    linarith

theorem recovery_iff {A B : Type*} (f : Ω → A) (g : Ω → B) :
    μ.cond (Setoid.ker f) (Setoid.ker g) = 0 ↔ Abstracts f g := by
  rw [cond_zero_iff, abstracts_iff]

/-- Exchange two finite sums, using symmetry of the relation on a block. -/
theorem integrate_mass (s : Finset Ω) (f : Ω → ℝ) :
    ∑ x ∈ s, f x * μ.mass Q x =
      ∑ y, μ.w y * ∑ x ∈ s with Q.r y x, f x := by
  unfold mass block
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [show Q.r x y = Q.r y x from propext ⟨Q.symm', Q.symm'⟩, mul_comm]

/-- Each nonempty joint cell receives exactly one unit of normalized mass. -/
theorem joint_normalized (y z : Ω) :
    ∑ x ∈ (block P y).filter (Q.r z), μ.w x / μ.mass (P ⊓ Q) x =
      if ∃ u, P.r y u ∧ Q.r z u then (1 : ℝ) else 0 := by
  split
  · rename_i h
    obtain ⟨u, hu, hz⟩ := h
    have he : (block P y).filter (Q.r z) = block (P ⊓ Q) u := by
      ext x
      rw [mem_filter, mem_block, mem_block]
      change _ ↔ P.r u x ∧ Q.r u x
      exact and_congr ⟨P.trans' (P.symm' hu), P.trans' hu⟩
        ⟨Q.trans' (Q.symm' hz), Q.trans' hz⟩
    rw [he]
    calc
      _ = ∑ x ∈ block (P ⊓ Q) u, μ.w x * (μ.mass (P ⊓ Q) u)⁻¹ := by
        refine sum_congr rfl (fun x hx => ?_)
        rw [← μ.mass_const _ ((mem_block _).mp hx), div_eq_mul_inv]
      _ = 1 := by
        rw [← sum_mul]
        exact mul_inv_cancel₀ (μ.mass_pos _ _).ne'
  · rename_i h
    exact sum_eq_zero (fun x hx => by
      rw [mem_filter, mem_block] at hx
      exact (h ⟨x,hx⟩).elim)

/-- Averaging over a P block recovers at most the mass of the common component. -/
theorem row_le (y : Ω) :
    ∑ x ∈ block P y, (μ.w x / μ.mass (P ⊓ Q) x) * μ.mass Q x ≤ μ.mass (P ⊔ Q) y := by
  rw [μ.integrate_mass Q (block P y) (fun x => μ.w x / μ.mass (P ⊓ Q) x)]
  unfold mass block
  rw [sum_filter]
  apply sum_le_sum
  intro z _
  change μ.w z * (∑ x ∈ (block P y).filter (Q.r z), μ.w x / μ.mass (P ⊓ Q) x) ≤ _
  rw [μ.joint_normalized]
  split
  · rename_i h
    obtain ⟨u, hu, hz⟩ := h
    have he := Observation.step_le_sup P Q (x := y) (y := z) ⟨u, hu, Q.symm' hz⟩
    rw [if_pos he, mul_one]
  · rw [mul_zero]
    split
    · exact (μ.pos z).le
    · exact le_rfl

/-- On an occupied cell this is conditional product mass divided by actual mass. -/
def ratio (x : Ω) : ℝ :=
  μ.mass P x * μ.mass Q x / (μ.mass (P ⊓ Q) x * μ.mass (P ⊔ Q) x)

theorem ratio_pos (x : Ω) : 0 < μ.ratio P Q x :=
  div_pos (mul_pos (μ.mass_pos _ _) (μ.mass_pos _ _))
    (mul_pos (μ.mass_pos _ _) (μ.mass_pos _ _))

theorem ratio_mean_le : ∑ x, μ.w x * μ.ratio P Q x ≤ 1 := by
  let f := fun x => ((μ.w x / μ.mass (P ⊓ Q) x) * μ.mass Q x) * (μ.mass (P ⊔ Q) x)⁻¹
  calc
    _ = ∑ x, f x * μ.mass P x := by
      apply sum_congr rfl
      intro x _
      dsimp [f, ratio]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ ∑ y, μ.w y := by
      rw [μ.integrate_mass P univ f]
      apply sum_le_sum
      intro y _
      apply mul_le_of_le_one_right (μ.pos y).le
      change ∑ x ∈ block P y, f x ≤ 1
      calc
        _ = (∑ x ∈ block P y, (μ.w x / μ.mass (P ⊓ Q) x) * μ.mass Q x) *
              (μ.mass (P ⊔ Q) y)⁻¹ := by
          rw [sum_mul]
          apply sum_congr rfl
          intro x hx
          have h : (P ⊔ Q).r y x := (show P ≤ P ⊔ Q from le_sup_left) ((mem_block _).mp hx)
          rw [μ.mass_const _ h]
        _ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (μ.mass_pos _ _), one_mul]
          exact μ.row_le P Q y
    _ = 1 := μ.total

theorem log_ratio_mean :
    ∑ x, μ.w x * Real.log (μ.ratio P Q x) =
      μ.H (P ⊓ Q) + μ.H (P ⊔ Q) - (μ.H P + μ.H Q) := by
  have he (x : Ω) : Real.log (μ.ratio P Q x) =
      Real.log (μ.mass P x) + Real.log (μ.mass Q x) -
        (Real.log (μ.mass (P ⊓ Q) x) + Real.log (μ.mass (P ⊔ Q) x)) := by
    unfold ratio
    rw [Real.log_div (mul_pos (μ.mass_pos _ _) (μ.mass_pos _ _)).ne'
      (mul_pos (μ.mass_pos _ _) (μ.mass_pos _ _)).ne',
      Real.log_mul (μ.mass_pos _ _).ne' (μ.mass_pos _ _).ne',
      Real.log_mul (μ.mass_pos _ _).ne' (μ.mass_pos _ _).ne']
  simp only [he, H, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  ring

theorem submodular : μ.H (P ⊓ Q) + μ.H (P ⊔ Q) ≤ μ.H P + μ.H Q := by
  rw [← sub_nonpos, ← μ.log_ratio_mean]
  calc
    _ ≤ ∑ x, μ.w x * (μ.ratio P Q x - 1) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (μ.ratio_pos P Q x)) (μ.pos x).le
    _ ≤ 0 := by
      simp only [mul_sub, mul_one, sum_sub_distrib, μ.total]
      exact sub_nonpos.mpr (μ.ratio_mean_le P Q)

theorem equality_iff :
    μ.H (P ⊓ Q) + μ.H (P ⊔ Q) = μ.H P + μ.H Q ↔ ∀ x, μ.ratio P Q x = 1 := by
  rw [← sub_eq_zero, ← μ.log_ratio_mean]
  constructor
  · intro h x
    by_contra hn
    have hs : ∑ x, μ.w x * Real.log (μ.ratio P Q x) <
        ∑ x, μ.w x * (μ.ratio P Q x - 1) :=
      sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (μ.ratio_pos P Q y)) (μ.pos y).le)
        ⟨x, mem_univ _, mul_lt_mul_of_pos_left
          (Real.log_lt_sub_one_of_pos (μ.ratio_pos P Q x) hn) (μ.pos x)⟩
    simp only [h, mul_sub, mul_one, sum_sub_distrib, μ.total] at hs
    linarith [μ.ratio_mean_le P Q]
  · intro h
    simp [h]

end Law
end STE.Operational.Shannon
