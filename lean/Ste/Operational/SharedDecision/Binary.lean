import Ste.Operational.SharedDecision

/-! # Optimal policies for two actions shared across all contexts -/

noncomputable section
namespace STE.Operational.SharedDecision.Model
open Finset Incidence Shannon
open scoped Classical
variable (M : Model)

def liftScore : (M.B → ℝ) →ₗ[ℝ] (Quotient M.Q → ℝ) where
  toFun h y := h (M.label y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fine := (M.law.predict M.P M.Q).comp M.liftScore
def coarse := (M.law.predictCommon M.P M.Q).comp M.liftScore

def best (f : Bool → M.B → ℝ) (a : Quotient M.P) : Bool :=
  decide (M.fine (f false) a ≤ M.fine (f true) a)

def value (f : Bool → M.B → ℝ) : ℝ := M.gain f (M.best f)

private theorem chosen (v : Bool → ℝ) :
    v (decide (v false ≤ v true)) = max (v false) (v true) := by
  by_cases h : v false ≤ v true
  · simp [h]
  · simp [h, max_eq_left (le_of_not_ge h)]

theorem gain_le_value (f : Bool → M.B → ℝ) (π : Quotient M.P → Bool) :
    M.gain f π ≤ M.value f := by
  apply sub_le_sub _ le_rfl
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (M.law.block_pos M.P a).le
  change M.fine (f (π a)) a ≤ M.fine (f (M.best f a)) a
  unfold best
  rw [chosen (fun i => M.fine (f i) a)]
  cases π a
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem value_eq_max (f : Bool → M.B → ℝ) :
    M.value f =
      (∑ a, M.law.blockMass M.P a * max (M.fine (f false) a) (M.fine (f true) a)) -
      ∑ a, M.law.blockMass M.P a * max (M.coarse (f false) a) (M.coarse (f true) a) := by
  unfold value gain Law.policyValue
  rw [← M.law.common_calibrated M.P M.Q (M.payoff f) (M.law.binaryCommon M.P M.Q (M.payoff f))]
  congr 1
  · refine sum_congr rfl fun a _ => congrArg (_ * ·) ?_
    exact chosen (fun i => M.fine (f i) a)
  · refine sum_congr rfl fun a _ => congrArg (_ * ·) ?_
    unfold Law.binaryCommon
    simp only [Law.commonMean_apply]
    exact chosen (fun i => M.coarse (f i) a)

private theorem max_identity {ι : Type} [Fintype ι] (m x y : ι → ℝ) :
    (∑ i, m i * max (x i) (y i)) * 2 =
      (∑ i, m i * x i) + (∑ i, m i * y i) + ∑ i, m i * |x i - y i| := by
  rw [sum_mul, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rcases le_total (x i) (y i) with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem calibrated (h : M.B → ℝ) :
    (∑ a, M.law.blockMass M.P a * M.coarse h a) =
      ∑ a, M.law.blockMass M.P a * M.fine h a :=
  M.law.common_calibrated M.P M.Q (fun (_ : Unit) => M.liftScore h) (fun _ => ())

/-- SD2. Only the difference between the two scores affects the optimal gain. -/
theorem value_eq_abs (f : Bool → M.B → ℝ) :
    M.value f = ((∑ a, M.law.blockMass M.P a * |M.fine (f false) a - M.fine (f true) a|) -
      ∑ a, M.law.blockMass M.P a * |M.coarse (f false) a - M.coarse (f true) a|) / 2 := by
  rw [value_eq_max]
  linarith only [max_identity (M.law.blockMass M.P) (M.fine (f false)) (M.fine (f true)),
    max_identity (M.law.blockMass M.P) (M.coarse (f false)) (M.coarse (f true)),
    M.calibrated (f false), M.calibrated (f true)]

end STE.Operational.SharedDecision.Model
