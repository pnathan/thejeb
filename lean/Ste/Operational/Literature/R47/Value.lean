import Ste.Operational.Literature.R47.Stability
import Ste.Operational.Literature.R47.Calibration
import Ste.Operational.Literature.R47.Decision

/-!
# Value of a finer reading for bounded decisions

Compare the expected reward of any P-dependent policy with a common-label
policy maximizing the common conditional mean. The latter is calibrated,
so only the competing policy contributes an error term to the mean bound.
-/
noncomputable section
namespace STE.Operational.Shannon.Law
open Finset STE.Operational.Incidence
open scoped Classical
variable {Ω A : Type*} [Fintype Ω] (μ : Law Ω) (P Q : Setoid Ω)

theorem tv_zero_iff_class :
    (∀ a, μ.rowTV P Q a = 0) ↔ Full P Q ∧ μ.logClass P Q = 0 := by
  rw [← μ.conditional_info_bridge, μ.info_zero]
  apply forall_congr'
  intro a
  have hp := μ.block_pos P a
  have hne : 2 * μ.blockMass P a ≠ 0 := by positivity
  rw [rowTV, div_eq_zero_iff, or_iff_left hne,
    sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)]
  simp [sub_eq_zero]

variable (f : A → Quotient Q → ℝ)

/-- Expected payoff of a policy that sees the first reading. -/
def policyValue (π : Quotient P → A) : ℝ :=
  ∑ a, μ.blockMass P a * μ.predict P Q (f (π a)) a

/-- Optimality at one outcome when the common-label action wins by a margin. -/
theorem margin_tv (hf : ∀ i b, f i b ∈ Set.Icc (0 : ℝ) 1)
    (a : Quotient P) (winner : A)
    (margin : ∀ i, i ≠ winner → 2 * μ.rowTV P Q a ≤
      μ.predictCommon P Q (f winner) a - μ.predictCommon P Q (f i) a) :
    ∀ i, μ.predict P Q (f i) a ≤ μ.predict P Q (f winner) a := by
  apply μ.margin_selects_optimal P Q f a _ winner _ margin
  intro i
  rw [abs_sub_comm]
  exact μ.predict_gap_le_tv P Q a _ (hf i)

/-- A local entropy budget is sufficient even if other observations are poor. -/
theorem margin_rowLoss (hf : ∀ i b, f i b ∈ Set.Icc (0 : ℝ) 1)
    (a : Quotient P) (winner : A) (γ : ℝ) (hγ : 0 ≤ γ)
    (margin : ∀ i, i ≠ winner → γ ≤
      μ.predictCommon P Q (f winner) a - μ.predictCommon P Q (f i) a)
    (budget : 2 * μ.rowLoss P Q a ≤ μ.blockMass P a * γ^2) :
    ∀ i, μ.predict P Q (f i) a ≤ μ.predict P Q (f winner) a := by
  apply μ.margin_tv P Q f hf a winner
  intro i hi
  refine le_trans ?_ (margin i hi)
  apply le_of_sq_le_sq _ hγ
  apply le_of_mul_le_mul_left _ (μ.block_pos P a)
  linarith only [μ.row_pinsker P Q a, budget]

/-- Bound the probability of any collection of strict decision reversals
with common-label winning margins at least γ. -/
theorem reversal_mass (hf : ∀ i b, f i b ∈ Set.Icc (0 : ℝ) 1)
    (γ : ℝ) (hγ : 0 ≤ γ) (bad : Finset (Quotient P))
    (flips : ∀ a ∈ bad, ∃ i j,
      γ ≤ μ.predictCommon P Q (f i) a - μ.predictCommon P Q (f j) a ∧
      μ.predict P Q (f i) a < μ.predict P Q (f j) a) :
    (∑ a ∈ bad, μ.blockMass P a) * γ^2 ≤ 2 * μ.conditionalInfo P Q := by
  have lower (a) (ha : a ∈ bad) : γ / 2 ≤ μ.rowTV P Q a := by
    obtain ⟨i, j, gap, flip⟩ := flips a ha
    have hi := (abs_le.mp (μ.predict_gap_le_tv P Q a _ (hf i))).1
    have hj := (abs_le.mp (μ.predict_gap_le_tv P Q a _ (hf j))).2
    linarith only [gap, flip, hi, hj]
  linarith only [μ.bad_mass P Q _ (div_nonneg hγ (by norm_num)) bad lower]

/-- Conditional comparison against the same common-label action for all P
outcomes in a component. The competitor can use any function of P. -/
theorem policy_gain_le_tv (hf : ∀ i b, f i b ∈ Set.Icc (0 : ℝ) 1)
    (π : Quotient P → A) (s : Common P Q → A)
    (wins : ∀ a, μ.predictCommon P Q (f (π a)) a ≤
      μ.predictCommon P Q (f (s (commonLabel P Q (.inl a)))) a) :
    μ.policyValue P Q f π - μ.policyValue P Q f (fun a => s (commonLabel P Q (.inl a))) ≤
      ∑ a, μ.blockMass P a * μ.rowTV P Q a := by
  unfold policyValue
  rw [← μ.common_calibrated P Q f s, ← sum_sub_distrib]
  apply sum_le_sum
  intro a _
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (μ.block_pos P a).le
  exact le_trans (sub_le_sub_left (wins a) _) ((le_abs_self _).trans
    (μ.predict_gap_le_tv P Q a _ (hf (π a))))

theorem policy_gain_le_info (hf : ∀ i b, f i b ∈ Set.Icc (0 : ℝ) 1)
    (π : Quotient P → A) (s : Common P Q → A)
    (wins : ∀ a i, μ.predictCommon P Q (f i) a ≤
      μ.predictCommon P Q (f (s (commonLabel P Q (.inl a)))) a) :
    μ.policyValue P Q f π - μ.policyValue P Q f (fun a => s (commonLabel P Q (.inl a))) ≤
      Real.sqrt (μ.conditionalInfo P Q / 2) :=
  (μ.policy_gain_le_tv P Q f hf π s (fun a => wins a (π a))).trans (μ.tv_average P Q)

/-- The same bound expressed entirely in the four Shannon entropies. -/
theorem policy_gain_le_slack (hf : ∀ i b, f i b ∈ Set.Icc (0 : ℝ) 1)
    (π : Quotient P → A) (s : Common P Q → A)
    (wins : ∀ a i, μ.predictCommon P Q (f i) a ≤
      μ.predictCommon P Q (f (s (commonLabel P Q (.inl a)))) a) :
    μ.policyValue P Q f π - μ.policyValue P Q f (fun a => s (commonLabel P Q (.inl a))) ≤
      Real.sqrt ((μ.H P + μ.H Q - (μ.H (P ⊓ Q) + μ.H (P ⊔ Q))) / 2) := by
  rw [μ.entropy_slack P Q, add_sub_cancel_left]
  exact μ.policy_gain_le_info P Q f hf π s wins

end STE.Operational.Shannon.Law
