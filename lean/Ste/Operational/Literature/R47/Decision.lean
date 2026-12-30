import Ste.Operational.Literature.R47.Prediction

/-! Decision bounds for common-label predictions. -/
namespace STE.Operational.Shannon.Law

variable {Ω A : Type*} [Fintype Ω] (μ : Law Ω) (P Q : Setoid Ω)
variable (f : A → Quotient Q → ℝ) (a : Quotient P) (ε : ℝ)

/-- If both prediction errors are bounded by ε, a common-label advantage
of at least 2ε over a competitor makes the winner truly at least as good. -/
theorem margin_competitor_optimal (winner competitor : A)
    (winner_error : |μ.predictCommon P Q (f winner) a - μ.predict P Q (f winner) a| ≤ ε)
    (competitor_error : |μ.predictCommon P Q (f competitor) a - μ.predict P Q (f competitor) a| ≤ ε)
    (margin : 2 * ε ≤ μ.predictCommon P Q (f winner) a - μ.predictCommon P Q (f competitor) a) :
    μ.predict P Q (f competitor) a ≤ μ.predict P Q (f winner) a := by
  have hw := (abs_le.mp winner_error).2
  have hc := (abs_le.mp competitor_error).1
  linarith

/-- A common-label winner with margin 2ε over every competitor is optimal at the P cell. -/
theorem margin_selects_optimal (winner : A)
    (error : ∀ action, |μ.predictCommon P Q (f action) a - μ.predict P Q (f action) a| ≤ ε)
    (margin : ∀ competitor, competitor ≠ winner →
      2 * ε ≤ μ.predictCommon P Q (f winner) a - μ.predictCommon P Q (f competitor) a) :
    ∀ competitor, μ.predict P Q (f competitor) a ≤ μ.predict P Q (f winner) a := by
  intro competitor
  by_cases h : competitor = winner
  · subst competitor
    exact le_rfl
  · exact μ.margin_competitor_optimal P Q f a ε winner competitor (error winner)
      (error competitor) (margin competitor h)

/-- Even without a strict margin, the true regret against a competitor is at most 2ε. -/
theorem common_winner_regret (winner competitor : A)
    (winner_error : |μ.predictCommon P Q (f winner) a - μ.predict P Q (f winner) a| ≤ ε)
    (competitor_error : |μ.predictCommon P Q (f competitor) a - μ.predict P Q (f competitor) a| ≤ ε)
    (wins : μ.predictCommon P Q (f competitor) a ≤ μ.predictCommon P Q (f winner) a) :
    μ.predict P Q (f competitor) a - μ.predict P Q (f winner) a ≤ 2 * ε := by
  have hw := (abs_le.mp winner_error).2
  have hc := (abs_le.mp competitor_error).1
  linarith

/-- A maximizer of the common-label prediction has regret at most 2ε for every action. -/
theorem common_winner_uniform_regret (winner : A)
    (error : ∀ action, |μ.predictCommon P Q (f action) a - μ.predict P Q (f action) a| ≤ ε)
    (wins : ∀ competitor, μ.predictCommon P Q (f competitor) a ≤ μ.predictCommon P Q (f winner) a) :
    ∀ competitor, μ.predict P Q (f competitor) a - μ.predict P Q (f winner) a ≤ 2 * ε := by
  intro competitor
  exact μ.common_winner_regret P Q f a ε winner competitor (error winner)
    (error competitor) (wins competitor)

end STE.Operational.Shannon.Law
