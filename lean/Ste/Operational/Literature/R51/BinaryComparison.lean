import Ste.Operational.Literature.R51.Example

/-!
# Deterministic binary comparison for the two channels in Example 18

A randomized binary test gives the probability of choosing true after each
output. For a stochastic channel the expected reward is a baseline plus the
sum of the test probabilities times their marginal gains. A deterministic
test can round each probability in the direction of that gain.
-/

noncomputable section
namespace STE.Operational.R51
open Finset
open scoped Classical
variable {S Y : Type*} [Fintype S] [Fintype Y]

def indicatorTest (s : Y → Bool) (y : Y) : ℝ := if s y then 1 else 0

omit [Fintype Y] in
theorem indicatorTest_valid (s : Y → Bool) : BinaryTest (indicatorTest s) := by
  intro y
  unfold indicatorTest
  split <;> simp

variable (p : S → ℝ) (r : S → Bool → ℝ) (K : Channel S Y)

def binaryReward (t : Y → ℝ) : ℝ :=
  ∑ x, p x * (r x false + testValue K t x * (r x true - r x false))

def outputGain (y : Y) : ℝ := ∑ x, p x * K x y * (r x true - r x false)

theorem binaryReward_expand (t : Y → ℝ) :
    binaryReward p r K t = (∑ x, p x * r x false) + ∑ y, t y * outputGain p r K y := by
  simp only [binaryReward, outputGain, testValue, mul_add, sum_add_distrib, sum_mul, mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  ring

theorem deterministic_rounding (t : Y → ℝ) (ht : BinaryTest t) :
    ∃ s : Y → Bool, binaryReward p r K t ≤ binaryReward p r K (indicatorTest s) := by
  refine ⟨fun y => decide (0 ≤ outputGain p r K y), ?_⟩
  rw [binaryReward_expand, binaryReward_expand]
  apply add_le_add_right
  apply sum_le_sum
  intro y _
  by_cases h : 0 ≤ outputGain p r K y
  · simp only [indicatorTest, decide_eq_true h, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right (ht y).2 h
  · simp only [indicatorTest, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (ht y).1 (le_of_not_ge h)

/-- Any deterministic binary rule after μ can be matched or bettered by a
deterministic rule after κ for the specified prior and rewards. -/
theorem kappa_binary_dominates (prior : Fin 3 → ℝ) (rwd : Fin 3 → Bool → ℝ)
    (rule : Fin 3 → Bool) :
    ∃ s : Fin 4 → Bool, binaryReward prior rwd mu (indicatorTest rule) ≤
      binaryReward prior rwd kappa (indicatorTest s) := by
  obtain ⟨t, ht, he⟩ := all_binary_tests_simulable _ (indicatorTest_valid rule)
  obtain ⟨s, hs⟩ := deterministic_rounding prior rwd kappa t ht
  refine ⟨s, ?_⟩
  simpa only [binaryReward, he] using hs

end STE.Operational.R51
