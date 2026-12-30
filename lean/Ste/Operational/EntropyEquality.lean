import Ste.Operational.Entropy

/-!
# Equality in the entropy lattice inequality

Conditional mutual information is the sum of nonnegative losses between
actual cell masses and conditional product masses, including missing cells.
-/

noncomputable section

namespace STE.Operational.Shannon.Law

open scoped Classical
open Finset STE.Operational.Incidence

/-- The single-cell loss, with the zero actual mass handled separately. -/
def loss (u v : ℝ) : ℝ :=
  if u = 0 then v else u * Real.log (u / v) + v - u

@[simp] theorem loss_at_zero (v : ℝ) : loss 0 v = v := by simp [loss]

theorem loss_of_ne_zero {u v : ℝ} (h : u ≠ 0) :
    loss u v = u * Real.log (u / v) + v - u := by simp [loss, h]

theorem log_strict {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ t - 1 ∧ (Real.log t = t - 1 ↔ t = 1) := by
  refine ⟨Real.log_le_sub_one_of_pos ht, ?_⟩
  constructor
  · intro h
    by_contra hne
    exact (Real.log_lt_sub_one_of_pos ht hne).ne h
  · rintro rfl
    simp

private theorem loss_scaled {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    loss u v = u * (v / u - 1 - Real.log (v / u)) := by
  rw [loss_of_ne_zero hu.ne', Real.log_div hu.ne' hv.ne', Real.log_div hv.ne' hu.ne']
  field_simp
  ring

theorem loss_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : 0 < u → 0 < v) :
    0 ≤ loss u v := by
  rcases hu.eq_or_lt with he | hu
  · simpa [← he] using hv
  · rw [loss_scaled hu (h hu)]
    exact mul_nonneg hu.le (sub_nonneg.mpr (log_strict (div_pos (h hu) hu)).1)

theorem loss_zero {u v : ℝ} (hu : 0 ≤ u) (_hv : 0 ≤ v) (h : 0 < u → 0 < v) :
    loss u v = 0 ↔ u = v := by
  rcases hu.eq_or_lt with he | hu
  · rw [← he, loss_at_zero, eq_comm]
  · rw [loss_scaled hu (h hu), mul_eq_zero, or_iff_right hu.ne', sub_eq_zero, eq_comm]
    exact (log_strict (div_pos (h hu) hu)).2.trans
      ((div_eq_iff hu.ne').trans (by simp [eq_comm]))

variable {Ω : Type*} [Fintype Ω] (μ : Law Ω) (P Q : Setoid Ω)

theorem dominated {a : Quotient P} {b : Quotient Q} (h : 0 < μ.jointMass P Q a b) :
    0 < μ.reference P Q a b := by
  obtain ⟨e, hl, hr⟩ := (μ.jointMass_pos_iff P Q a b).mp h
  exact (μ.reference_pos P Q a b).mpr (by simpa only [hl, hr] using label_agrees P Q e)

theorem reference_hit (e : Edge P Q) :
    μ.reference P Q (leftBlock P Q e) (rightBlock P Q e) =
      μ.blockMass P (leftBlock P Q e) * μ.blockMass Q (rightBlock P Q e) /
        μ.blockMass (P ⊔ Q) (commonBlock P Q e) := by
  induction e using Quotient.ind with | _ x =>
  change μ.reference P Q (Quotient.mk P x) (Quotient.mk Q x) = _
  rw [reference, commonLabel_left, commonLabel_right, if_pos rfl]
  rfl

theorem logRatio_joint (e : Edge P Q) :
    μ.logRatio P Q e =
      Real.log (μ.jointMass P Q (leftBlock P Q e) (rightBlock P Q e) /
        μ.reference P Q (leftBlock P Q e) (rightBlock P Q e)) := by
  rw [reference_hit, joint_hit, div_div_eq_mul_div, logRatio]

theorem info_pairs :
    μ.conditionalInfo P Q =
      ∑ a, ∑ b, μ.jointMass P Q a b * Real.log (μ.jointMass P Q a b / μ.reference P Q a b) := by
  let f (x : Ω) := (Quotient.mk P x, Quotient.mk Q x)
  let g (p : Quotient P × Quotient Q) :=
    Real.log (μ.jointMass P Q p.1 p.2 / μ.reference P Q p.1 p.2)
  calc
    μ.conditionalInfo P Q = ∑ p, μ.pushMass f p * g p := by
      rw [sum_push, conditionalInfo_world, ← sum_neg_distrib]
      apply sum_congr rfl
      intro x _
      rw [← mul_neg, ← μ.logRatio_mk P Q x, μ.logRatio_joint P Q]
      rfl
    _ = _ := by rw [← univ_product_univ, sum_product]; rfl

private theorem loss_eq (u v : ℝ) : loss u v = u * Real.log (u / v) + v - u := by
  by_cases h : u = 0
  · simp [h]
  · exact loss_of_ne_zero h

theorem info_loss :
    μ.conditionalInfo P Q = ∑ a, ∑ b, loss (μ.jointMass P Q a b) (μ.reference P Q a b) := by
  rw [info_pairs]
  simp only [loss_eq, sum_sub_distrib, sum_add_distrib,
    (μ.reference_total P Q).1, (μ.reference_total P Q).2, add_sub_cancel_right]

private theorem cell_loss_nonneg (a : Quotient P) (b : Quotient Q) :
    0 ≤ loss (μ.jointMass P Q a b) (μ.reference P Q a b) :=
  loss_nonneg (μ.jointMass_nonneg P Q a b) (μ.reference_nonneg P Q a b) (μ.dominated P Q)

theorem info_nonneg : 0 ≤ μ.conditionalInfo P Q := by
  rw [info_loss]
  exact sum_nonneg fun a _ => sum_nonneg fun b _ => μ.cell_loss_nonneg P Q a b

theorem entropy_lattice_inequality :
    μ.H (P ⊓ Q) + μ.H (P ⊔ Q) ≤ μ.H P + μ.H Q := by
  rw [μ.entropy_slack P Q]
  exact le_add_of_nonneg_right (μ.info_nonneg P Q)

theorem info_zero : μ.conditionalInfo P Q = 0 ↔
    ∀ a b, μ.jointMass P Q a b = μ.reference P Q a b := by
  rw [info_loss, Fintype.sum_eq_zero_iff_of_nonneg
    (fun a => sum_nonneg fun b _ => μ.cell_loss_nonneg P Q a b), funext_iff]
  apply forall_congr'
  intro a
  rw [Pi.zero_apply, Fintype.sum_eq_zero_iff_of_nonneg (μ.cell_loss_nonneg P Q a), funext_iff]
  simp only [Pi.zero_apply]
  exact forall_congr' fun b =>
    loss_zero (μ.jointMass_nonneg P Q a b) (μ.reference_nonneg P Q a b) (μ.dominated P Q)

theorem zero_full (h : μ.conditionalInfo P Q = 0) : Full P Q := by
  intro a b hab
  apply (μ.jointMass_pos_iff P Q a b).mp
  rw [(μ.info_zero P Q).mp h a b]
  exact (μ.reference_pos P Q a b).mpr hab

theorem zero_logRatio (h : μ.conditionalInfo P Q = 0) (e : Edge P Q) :
    μ.logRatio P Q e = 0 := by
  rw [logRatio_joint, ← (μ.info_zero P Q).mp h, joint_hit,
    div_self (μ.block_pos _ _).ne', Real.log_one]

end STE.Operational.Shannon.Law
