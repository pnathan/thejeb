import Ste.Operational.Literature.R47.Stability

/-!
# Opposite decisions from a discarded distinction

The separating payoff realizes the row's total variation. A constant
payoff halfway between its two predictions produces equal and opposite
preferences.
-/

noncomputable section

namespace STE.Operational.Shannon.Law

open Finset
open scoped Classical

variable {Ω : Type*} [Fintype Ω] (μ : Law Ω) (P Q : Setoid Ω)

theorem predictCommon_const (c : ℝ) :
    μ.predictCommon P Q (fun _ => c) = fun _ => c := by
  funext a
  rw [μ.predictCommon_apply]
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← sum_mul, μ.reference_row, mul_inv_cancel₀ (μ.block_pos _ _).ne', one_mul]

private theorem normalized_expectation_mem {B : Type*} [Fintype B]
    (w f : B → ℝ) (m : ℝ) (hm : 0 < m) (hw : ∀ b, 0 ≤ w b)
    (htotal : ∑ b, w b = m) (hf : ∀ b, f b ∈ Set.Icc (0 : ℝ) 1) :
    (∑ b, w b / m * f b) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨sum_nonneg fun b _ => mul_nonneg (div_nonneg (hw b) hm.le) (hf b).1, ?_⟩
  calc
    _ ≤ ∑ b, w b / m := sum_le_sum fun b _ =>
      mul_le_of_le_one_right (div_nonneg (hw b) hm.le) (hf b).2
    _ = 1 := by
      simp only [div_eq_mul_inv]
      rw [← sum_mul, htotal, mul_inv_cancel₀ hm.ne']

theorem predict_mem_unit (a : Quotient P) (f : Quotient Q → ℝ)
    (hf : ∀ b, f b ∈ Set.Icc (0 : ℝ) 1) :
    μ.predict P Q f a ∈ Set.Icc (0 : ℝ) 1 :=
  normalized_expectation_mem (μ.jointMass P Q a) f _ (μ.block_pos P a)
    (μ.jointMass_nonneg P Q a) (μ.marginal_left P Q a) hf

theorem predictCommon_mem_unit (a : Quotient P) (f : Quotient Q → ℝ)
    (hf : ∀ b, f b ∈ Set.Icc (0 : ℝ) 1) :
    μ.predictCommon P Q f a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [μ.predictCommon_apply]
  exact normalized_expectation_mem (μ.reference P Q a) f _ (μ.block_pos P a)
    (μ.reference_nonneg P Q a) (μ.reference_row P Q a) hf

/-- A positive local prediction gap reverses the choice between two bounded
payoffs, with exactly half the row total variation as each preference margin. -/
theorem two_action_reversal (a : Quotient P) (h : 0 < μ.rowTV P Q a) :
    ∃ (f : Quotient Q → ℝ) (c : ℝ),
      (∀ b, f b ∈ Set.Icc (0 : ℝ) 1) ∧ c ∈ Set.Icc (0 : ℝ) 1 ∧
      0 < μ.rowTV P Q a / 2 ∧
      μ.predictCommon P Q (fun _ => c) a - μ.predictCommon P Q f a = μ.rowTV P Q a / 2 ∧
      μ.predict P Q f a - μ.predict P Q (fun _ => c) a = μ.rowTV P Q a / 2 := by
  let f := μ.separatingPayoff P Q a
  let c := (μ.predict P Q f a + μ.predictCommon P Q f a) / 2
  have hf : ∀ b, f b ∈ Set.Icc (0 : ℝ) 1 := μ.separatingPayoff_mem P Q a
  have hp := μ.predict_mem_unit P Q a f hf
  have hq := μ.predictCommon_mem_unit P Q a f hf
  have hgap : μ.predict P Q f a - μ.predictCommon P Q f a = μ.rowTV P Q a :=
    μ.separatingPayoff_gap P Q a
  refine ⟨f, c, hf, ⟨?_, ?_⟩, half_pos h, ?_, ?_⟩
  · dsimp only [c]
    exact div_nonneg (add_nonneg hp.1 hq.1) (by norm_num)
  · dsimp only [c]
    linarith only [hp.2, hq.2]
  · rw [μ.predictCommon_const]
    dsimp only [c]
    linarith only [hgap]
  · rw [μ.predict_const]
    dsimp only [c]
    linarith only [hgap]

end STE.Operational.Shannon.Law
