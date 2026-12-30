import Ste.Operational.EntropyEquality
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A scalar lower bound for the entropy loss

The normalized difference has a minimum at one. Its second derivative is
nonnegative on positive reals because `(t + 2)^3 - 27 * t = (t - 1)^2 * (t + 8)`.
-/

namespace STE.Operational.Shannon.Law

open Set

private noncomputable def gap (t : ℝ) : ℝ :=
  t * Real.log t - (5 / 2) * t + 7 - (27 / 2) / (t + 2)

private noncomputable def slope (t : ℝ) : ℝ :=
  Real.log t - 3 / 2 + (27 / 2) / (t + 2)^2

private theorem hasDerivAt_gap {t : ℝ} (ht : 0 < t) : HasDerivAt gap (slope t) t := by
  have ht₂ : 0 < t + 2 := by positivity
  have hi := hasDerivAt_id t
  have hf := (hasDerivAt_const t (27 / 2 : ℝ)).div (hi.add_const 2) ht₂.ne'
  convert (((hi.mul (Real.hasDerivAt_log ht.ne')).sub (hi.const_mul (5 / 2))).add_const 7).sub hf using 1 <;> try rfl
  simp only [slope, id_eq]
  field_simp
  ring

private theorem hasDerivAt_slope {t : ℝ} (ht : 0 < t) :
    HasDerivAt slope (t⁻¹ - 27 / (t + 2)^3) t := by
  have ht₂ : 0 < t + 2 := by positivity
  have hi := hasDerivAt_id t
  have hf := (hasDerivAt_const t (27 / 2 : ℝ)).div ((hi.add_const 2).pow 2) (pow_ne_zero 2 ht₂.ne')
  convert ((Real.hasDerivAt_log ht.ne').sub_const (3 / 2)).add hf using 1 <;> try rfl
  simp only [id_eq, Pi.pow_apply]
  field_simp
  ring

private theorem slope_mono : MonotoneOn slope (Ioi (0 : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · exact fun t ht => (hasDerivAt_slope ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hasDerivAt_slope (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have h : 0 < t := interior_subset ht
    have h₂ : 0 < t + 2 := by positivity
    rw [(hasDerivAt_slope h).deriv, sub_nonneg, ← one_div,
      div_le_div_iff₀ (pow_pos h₂ _) h]
    nlinarith only [mul_nonneg (sq_nonneg (t - 1)) (show 0 ≤ t + 8 by positivity)]

private theorem gap_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ gap t := by
  have hOne : (1 : ℝ) ∈ Ioi 0 := mem_Ioi.mpr zero_lt_one
  have h₁ : slope 1 = 0 := by norm_num [slope]
  have h₂ : gap 1 = 0 := by norm_num [gap]
  have hc : ContinuousOn gap (Ioi (0 : ℝ)) :=
    fun x hx => (hasDerivAt_gap hx).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ gap (Ioi (0 : ℝ)) :=
    fun x hx => (hasDerivAt_gap hx).differentiableAt.differentiableWithinAt
  rcases lt_trichotomy t 1 with hlt | he | hgt
  · obtain ⟨c, hci, hec⟩ := exists_deriv_eq_slope gap hlt
      (hc.mono fun _ hx => ht.trans_le hx.1) (hd.mono fun _ hx => ht.trans hx.1)
    have hc₀ : 0 < c := ht.trans hci.1
    have hcs : slope c ≤ 0 := by
      rw [← h₁]
      exact slope_mono hc₀ hOne hci.2.le
    rw [(hasDerivAt_gap hc₀).deriv, h₂] at hec
    rw [hec, div_le_iff₀ (sub_pos.mpr hlt), zero_mul, zero_sub, neg_nonpos] at hcs
    exact hcs
  · rw [he, h₂]
  · obtain ⟨c, hci, hec⟩ := exists_deriv_eq_slope gap hgt
      (hc.mono fun _ hx => zero_lt_one.trans_le hx.1) (hd.mono fun _ hx => zero_lt_one.trans hx.1)
    have hc₀ : 0 < c := zero_lt_one.trans hci.1
    have hcs : 0 ≤ slope c := by
      rw [← h₁]
      exact slope_mono hOne hc₀ hci.1.le
    rw [(hasDerivAt_gap hc₀).deriv, h₂, sub_zero] at hec
    rw [hec, le_div_iff₀ (sub_pos.mpr hgt), zero_mul] at hcs
    exact hcs

private theorem normalized_bound {t : ℝ} (ht : 0 < t) :
    3 * (t - 1)^2 ≤ 2 * (t + 2) * (t * Real.log t + 1 - t) := by
  have h := mul_nonneg (show 0 ≤ 2 * (t + 2) by positivity) (gap_nonneg ht)
  have he : 2 * (t + 2) * gap t =
      2 * (t + 2) * (t * Real.log t + 1 - t) - 3 * (t - 1)^2 := by
    unfold gap
    field_simp
    ring
  exact sub_nonneg.mp (he ▸ h)

/-- A quadratic lower bound on the scalar loss, including zero actual mass. -/
theorem loss_pinsker {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : 0 < u → 0 < v) :
    3 * (u - v)^2 ≤ 2 * (u + 2 * v) * loss u v := by
  rcases hu.eq_or_lt with he | hu
  · rw [← he, loss_at_zero]
    calc
      _ = 3 * (v * v) := by ring
      _ ≤ 4 * (v * v) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hv hv)
      _ = _ := by ring
  · have hv := h hu
    have hl : 3 * (u - v)^2 = v^2 * (3 * (u / v - 1)^2) := by
      field_simp
    have hr : 2 * (u + 2 * v) * loss u v =
        v^2 * (2 * (u / v + 2) * (u / v * Real.log (u / v) + 1 - u / v)) := by
      rw [loss_of_ne_zero hu.ne']
      field_simp
    rw [hl, hr]
    exact mul_le_mul_of_nonneg_left (normalized_bound (div_pos hu hv)) (sq_nonneg v)

end STE.Operational.Shannon.Law
