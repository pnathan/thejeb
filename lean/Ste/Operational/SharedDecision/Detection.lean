import Ste.Operational.SharedDecision.Threshold

/-! # Shared binary decisions detect every nonzero defect qualitatively -/
noncomputable section
namespace STE.Operational.SharedDecision.Model
open Finset Incidence Shannon
open scoped Classical
variable (M : Model)

def indicator (b : M.B) (j : M.B) : ℝ := if j = b then 1 else 0

theorem indicator_mem (b j : M.B) : M.indicator b j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold indicator
  split <;> simp

/-- Within one common component, a name identifies at most one outcome.
All the other copies have zero weight in both predictors. -/
theorem shift_zero_iff : (∀ a b, M.shift a b = 0) ↔ M.defect = 0 := by
  constructor
  · intro h
    apply (M.law.info_zero M.P M.Q).mpr
    intro a y
    by_cases hc : commonLabel M.P M.Q (.inl a) = commonLabel M.P M.Q (.inr y)
    · have isolate (w : Quotient M.Q → ℝ)
          (hw : ∀ z, commonLabel M.P M.Q (.inl a) ≠ commonLabel M.P M.Q (.inr z) → w z = 0) :
          (∑ z, w z / M.law.blockMass M.P a * (if M.label z = M.label y then 1 else 0)) =
            w y / M.law.blockMass M.P a := by
        rw [sum_eq_single y]
        · simp
        · intro z _ hzy
          split
          next he =>
            have hz : commonLabel M.P M.Q (.inl a) ≠ commonLabel M.P M.Q (.inr z) :=
              fun eq => hzy (M.copies.1 (Prod.ext (eq.symm.trans hc) he))
            rw [hw z hz, zero_div, zero_mul]
          next => exact mul_zero _
        · simp
      have e := sub_eq_zero.mp (h a (M.label y))
      unfold prior at e
      rw [M.law.predictCommon_apply] at e
      apply (div_left_inj' (M.law.block_pos M.P a).ne').mp
      exact (isolate _ (fun _ => M.law.common_joint_zero M.P M.Q (a := a))).symm.trans
        (e.trans (isolate _ (fun _ => M.law.common_reference_zero M.P M.Q (a := a))))
    · rw [M.law.common_joint_zero M.P M.Q hc, M.law.common_reference_zero M.P M.Q hc]
  · intro h a b
    unfold shift prior
    rw [(M.law.predict_eq_iff_info M.P M.Q).mpr h, sub_self]

/-- A single name and a single sure payoff suffice. No rank or balance condition. -/
theorem exists_name_test (hd : M.defect ≠ 0) :
    ∃ b, ∃ t ∈ insert 0 (insert 1 (M.knots (M.indicator b))), t ∈ Set.Icc (0 : ℝ) 1 ∧
      0 < M.value (M.task (M.indicator b) t) := by
  have hn := mt M.shift_zero_iff.mp hd
  push Not at hn
  obtain ⟨a, b, h⟩ := hn
  have he : 0 < M.energy (M.indicator b) := by
    apply sum_pos'
    · intro i _
      exact mul_nonneg (M.law.block_pos _ _).le (sq_nonneg _)
    · exact ⟨a, mem_univ _, mul_pos (M.law.block_pos _ _) (sq_pos_of_ne_zero h)⟩
  obtain ⟨t, ht, ht', hv⟩ := M.exists_threshold _ (M.indicator_mem b)
  exact ⟨b, t, ht, ht', lt_of_lt_of_le (half_pos he) hv⟩

def sufficient : Prop :=
  ∀ f : Bool → M.B → ℝ, (∀ i b, f i b ∈ Set.Icc (0 : ℝ) 1) →
    ∀ π, M.gain f π ≤ 0

theorem sufficient_iff_defect : M.sufficient ↔ M.defect = 0 := by
  constructor
  · intro hs
    by_contra hd
    obtain ⟨b, t, _, ht, hv⟩ := M.exists_name_test hd
    have hb : ∀ i j, M.task (M.indicator b) t i j ∈ Set.Icc (0 : ℝ) 1 := by
      intro i j
      cases i
      · exact M.indicator_mem b j
      · exact ht
    exact hv.not_ge (hs _ hb _)
  · intro hd f hf π
    simpa [hd] using M.gain_upper f hf π

theorem sufficient_iff_class :
    M.sufficient ↔ Full M.P M.Q ∧ M.law.logClass M.P M.Q = 0 :=
  M.sufficient_iff_defect.trans (M.law.conditional_info_bridge M.P M.Q)

end STE.Operational.SharedDecision.Model
