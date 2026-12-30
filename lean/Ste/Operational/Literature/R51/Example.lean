import Ste.Operational.Literature.R02.Observations
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.Tuple.Basic

/-! Bertschinger–Rauh Example 18: binary tests versus channel postprocessing. -/
noncomputable section
namespace STE.Operational.R51
open scoped BigOperators

/-- A finite real channel, indexed first by state and then by observation. -/
abbrev Channel (S Y : Type*) := S → Y → ℝ

def Stochastic {S Y : Type*} [Fintype Y] (κ : Channel S Y) : Prop :=
  (∀ s y, 0 ≤ κ s y) ∧ ∀ s, ∑ y, κ s y = 1

def Postprocesses {S Y Z : Type*} [Fintype Y] [Fintype Z] (κ : Channel S Y) (μ : Channel S Z) : Prop :=
  ∃ K : Channel Y Z, Stochastic K ∧ ∀ s z, μ s z = ∑ y, κ s y * K y z

def testValue {S Y : Type*} [Fintype Y] (κ : Channel S Y) (test : Y → ℝ) (s : S) : ℝ :=
  ∑ y, κ s y * test y

def BinaryTest {Y : Type*} (t : Y → ℝ) : Prop := ∀ y, 0 ≤ t y ∧ t y ≤ 1

def kappa : Channel (Fin 3) (Fin 4) :=
  ![![1/2, 0, 0, 1/2], ![0, 1/2, 0, 1/2], ![0, 0, 1/2, 1/2]]

def mu : Channel (Fin 3) (Fin 3) :=
  ![![1/2, 1/2, 0], ![1/2, 0, 1/2], ![0, 1/2, 1/2]]

theorem kappa_stochastic : Stochastic kappa := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [kappa]
  · intro i
    fin_cases i <;> norm_num [kappa, Fin.sum_univ_succ]

theorem mu_stochastic : Stochastic mu := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [mu]
  · intro i
    fin_cases i <;> norm_num [mu, Fin.sum_univ_succ]

/-- The three zero entries force the fourth postprocessing row to be zero. -/
theorem no_stochastic_postprocessing : ¬ Postprocesses kappa mu := by
  rintro ⟨K, ⟨hn,hs⟩, he⟩
  have h0 := he 2 0
  have h1 := he 1 1
  have h2 := he 0 2
  simp [kappa, mu, Fin.sum_univ_succ] at h0 h1 h2
  have r0 := hn 3 0
  have r1 := hn 3 1
  have r2 := hn 3 2
  have s0 := hn 2 0
  have s1 := hn 1 1
  have s2 := hn 0 2
  have hsum := hs 3
  norm_num [Fin.sum_univ_succ] at hsum
  linarith

/-- One common fourth-coordinate value suffices for all three rows. -/
def sharedValue (t : Fin 3 → ℝ) : ℝ :=
  max 0 (max (t 0 + t 1 - 1) (max (t 0 + t 2 - 1) (t 1 + t 2 - 1)))

def simulator (t : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![t 0 + t 1 - sharedValue t, t 0 + t 2 - sharedValue t,
    t 1 + t 2 - sharedValue t, sharedValue t]

theorem shared_bounds (t : Fin 3 → ℝ) (ht : BinaryTest t) :
    0 ≤ sharedValue t ∧ sharedValue t ≤ 1 ∧
    0 ≤ t 0 + t 1 - sharedValue t ∧ t 0 + t 1 - sharedValue t ≤ 1 ∧
    0 ≤ t 0 + t 2 - sharedValue t ∧ t 0 + t 2 - sharedValue t ≤ 1 ∧
    0 ≤ t 1 + t 2 - sharedValue t ∧ t 1 + t 2 - sharedValue t ≤ 1 := by
  obtain ⟨h0,h0'⟩ := ht 0
  obtain ⟨h1,h1'⟩ := ht 1
  obtain ⟨h2,h2'⟩ := ht 2
  let z := sharedValue t
  have hz0 : 0 ≤ z := le_max_left _ _
  have hza : t 0 + t 1 - 1 ≤ z := le_trans (le_max_left _ _) (le_max_right _ _)
  have hzb : t 0 + t 2 - 1 ≤ z := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hzc : t 1 + t 2 - 1 ≤ z := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hz1 : z ≤ 1 := by
    dsimp [z, sharedValue]
    exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have hz01 : z ≤ t 0 + t 1 := by
    dsimp [z, sharedValue]
    exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have hz02 : z ≤ t 0 + t 2 := by
    dsimp [z, sharedValue]
    exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have hz12 : z ≤ t 1 + t 2 := by
    dsimp [z, sharedValue]
    exact max_le (by linarith) (max_le (by linarith) (max_le (by linarith) (by linarith)))
  dsimp [z] at *
  exact ⟨hz0,hz1,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem simulator_valid (t : Fin 3 → ℝ) (ht : BinaryTest t) : BinaryTest (simulator t) := by
  have hb := shared_bounds t ht
  intro i
  rcases hb with ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
  fin_cases i <;> simp [simulator] <;> constructor <;> linarith

theorem simulator_matches (t : Fin 3 → ℝ) (i : Fin 3) :
    testValue kappa (simulator t) i = testValue mu t i := by
  fin_cases i <;> simp [testValue, simulator, kappa, mu, Fin.sum_univ_succ] <;> ring

/-- Every randomized binary test after μ can be simulated after κ. -/
theorem all_binary_tests_simulable : ∀ t : Fin 3 → ℝ, BinaryTest t →
    ∃ u : Fin 4 → ℝ, BinaryTest u ∧ ∀ i, testValue kappa u i = testValue mu t i :=
  fun t ht => ⟨simulator t, simulator_valid t ht, simulator_matches t⟩

/-- Reward one for choosing a state different from the true state. -/
def differentReward (state action : Fin 3) : ℝ := if state = action then 0 else 1

def uniformValue {Y : Type*} [Fintype Y] (κ : Channel (Fin 3) Y) (d : Y → Fin 3) : ℝ :=
  ∑ i, ∑ y, (1 / 3 : ℝ) * κ i y * differentReward i (d y)

def missingState : Fin 3 → Fin 3 := ![2, 1, 0]

theorem mu_value_one : uniformValue mu missingState = 1 := by
  have hm0 : missingState 0 = 2 := rfl
  have hm1 : missingState 1 = 1 := rfl
  have hm2 : missingState 2 = 0 := rfl
  simp [uniformValue, mu, Fin.sum_univ_succ, hm0, hm1, hm2, differentReward]
  norm_num [Fin.ext_iff]

theorem reward_le_one (i j : Fin 3) : differentReward i j ≤ 1 := by
  unfold differentReward
  split <;> norm_num

theorem shared_reward_sum (j : Fin 3) :
    differentReward 0 j + differentReward 1 j + differentReward 2 j = 2 := by
  fin_cases j <;> norm_num [differentReward, Fin.ext_iff]

/-- The common fourth observation alone forces at least one-sixth expected loss. -/
theorem kappa_value_le (d : Fin 4 → Fin 3) : uniformValue kappa d ≤ 5 / 6 := by
  have h0 := reward_le_one 0 (d 0)
  have h1 := reward_le_one 1 (d 1)
  have h2 := reward_le_one 2 (d 2)
  have h3 := shared_reward_sum (d 3)
  have hv : uniformValue kappa d =
      (differentReward 0 (d 0) + differentReward 1 (d 1) + differentReward 2 (d 2) +
       differentReward 0 (d 3) + differentReward 1 (d 3) + differentReward 2 (d 3)) / 6 := by
    simp [uniformValue, kappa, Fin.sum_univ_succ]
    ring
  rw [hv]
  linarith

theorem three_action_gap : ∃ d : Fin 3 → Fin 3,
    uniformValue mu d = 1 ∧ ∀ e : Fin 4 → Fin 3, uniformValue kappa e ≤ 5 / 6 :=
  ⟨missingState, mu_value_one, kappa_value_le⟩

end STE.Operational.R51
