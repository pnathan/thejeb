import Ste.Operational.Literature.R47.Prediction

/-!
# A sharp local test for discarding distinctions

Given one P outcome, compare the two conditional laws of Q induced by the
outcome and by its common label. Total variation gives the worst prediction
error for a payoff between zero and one. The maximizing event may depend on
the P outcome. No assertion of a simultaneous maximizing event is needed.
-/

noncomputable section
namespace STE.Operational.Shannon.Law
open Finset
open scoped Classical
variable {Ω : Type*} [Fintype Ω] (μ : Law Ω) (P Q : Setoid Ω)

/-- Total variation of the two conditional distributions at one observation. -/
def rowTV (a : Quotient P) : ℝ :=
  (∑ b, |μ.jointMass P Q a b - μ.reference P Q a b|) / (2 * μ.blockMass P a)

theorem rowTV_nonneg (a : Quotient P) : 0 ≤ μ.rowTV P Q a :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by have := μ.block_pos P a; positivity)

theorem rowTV_le_one (a : Quotient P) : μ.rowTV P Q a ≤ 1 := by
  apply (div_le_iff₀ (show 0 < 2 * μ.blockMass P a from by have := μ.block_pos P a; positivity)).mpr
  calc
    _ ≤ ∑ b, (μ.jointMass P Q a b + μ.reference P Q a b) := by
      apply sum_le_sum
      intro b _
      have h := μ.jointMass_nonneg P Q a b
      have k := μ.reference_nonneg P Q a b
      exact abs_le.mpr (by constructor <;> linarith)
    _ = _ := by rw [sum_add_distrib, μ.marginal_left, μ.reference_row]; ring

private theorem scaled_gap (a : Quotient P) (f : Quotient Q → ℝ) :
    2 * μ.blockMass P a * (μ.predict P Q f a - μ.predictCommon P Q f a) =
    ∑ b, (μ.jointMass P Q a b - μ.reference P Q a b) * (2 * f b - 1) := by
  rw [μ.predictCommon_apply]
  change 2 * μ.blockMass P a * ((∑ b, μ.jointMass P Q a b / μ.blockMass P a * f b) - _) = _
  have hz : ∑ b, (μ.jointMass P Q a b - μ.reference P Q a b) = 0 := by
    rw [sum_sub_distrib, μ.marginal_left, μ.reference_row, sub_self]
  rw [← sum_sub_distrib, mul_sum]
  conv_rhs => rw [← add_zero (∑ b, _), ← hz, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  have hp := (μ.block_pos P a).ne'
  field_simp
  ring

theorem predict_gap_le_tv (a : Quotient P) (f : Quotient Q → ℝ)
    (hf : ∀ b, f b ∈ Set.Icc (0 : ℝ) 1) :
    |μ.predict P Q f a - μ.predictCommon P Q f a| ≤ μ.rowTV P Q a := by
  have hp : 0 < 2 * μ.blockMass P a := by have := μ.block_pos P a; positivity
  rw [rowTV, le_div_iff₀ hp, mul_comm, ← abs_of_pos hp, ← abs_mul, μ.scaled_gap]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (by
    obtain ⟨hl, hu⟩ := hf b
    constructor <;> linarith))

/-- A binary test witnessing the entire local prediction discrepancy. -/
def separatingPayoff (a : Quotient P) (b : Quotient Q) : ℝ :=
  if μ.reference P Q a b ≤ μ.jointMass P Q a b then 1 else 0

theorem separatingPayoff_mem (a : Quotient P) (b : Quotient Q) :
    μ.separatingPayoff P Q a b ∈ Set.Icc (0 : ℝ) 1 := by
  unfold separatingPayoff
  split <;> simp

theorem separatingPayoff_gap (a : Quotient P) :
    μ.predict P Q (μ.separatingPayoff P Q a) a -
      μ.predictCommon P Q (μ.separatingPayoff P Q a) a = μ.rowTV P Q a := by
  have hp : 0 < 2 * μ.blockMass P a := by have := μ.block_pos P a; positivity
  rw [rowTV, eq_div_iff hp.ne', mul_comm, μ.scaled_gap]
  apply sum_congr rfl
  intro b _
  unfold separatingPayoff
  split
  · rename_i h
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  · rename_i h
    rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
    ring

theorem rowTV_le_iff (a : Quotient P) (ε : ℝ) :
    μ.rowTV P Q a ≤ ε ↔ ∀ f : Quotient Q → ℝ, (∀ b, f b ∈ Set.Icc (0 : ℝ) 1) →
      |μ.predict P Q f a - μ.predictCommon P Q f a| ≤ ε := by
  constructor
  · exact fun h f hf => (μ.predict_gap_le_tv P Q a f hf).trans h
  · intro h
    have he := h _ (μ.separatingPayoff_mem P Q a)
    rwa [μ.separatingPayoff_gap, abs_of_nonneg (μ.rowTV_nonneg P Q a)] at he

end STE.Operational.Shannon.Law
