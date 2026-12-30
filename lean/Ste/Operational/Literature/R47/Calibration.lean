import Ste.Operational.Literature.R47.Prediction

/-! Calibration of a policy that depends only on the common label. -/
noncomputable section
namespace STE.Operational.Shannon.Law
open scoped Classical
open Finset STE.Operational.Incidence

variable {Ω A : Type*} [Fintype Ω] (μ : Law Ω) (P Q : Setoid Ω)

/-- The reference distribution has the correct Q marginal. -/
theorem common_reference_column (b : Quotient Q) :
    ∑ a, μ.reference P Q a b = μ.blockMass Q b := by
  let c := commonLabel P Q (.inr b)
  calc
    _ = ∑ a ∈ univ.filter (fun a : Quotient P => commonLabel P Q (.inl a) = c),
        (μ.blockMass Q b / μ.blockMass (P ⊔ Q) c) * μ.blockMass P a := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a _
      unfold reference
      by_cases h : commonLabel P Q (.inl a) = c
      · rw [if_pos h, if_pos h]
        dsimp [c] at h ⊢
        rw [h]
        ring
      · rw [if_neg h, if_neg h]
    _ = μ.blockMass Q b := by
      rw [← mul_sum, μ.component_mass_left, div_mul_cancel₀ _ (μ.block_pos _ _).ne']

/-- Actual cell mass vanishes across different common labels. -/
theorem common_joint_zero {a : Quotient P} {b : Quotient Q}
    (h : commonLabel P Q (.inl a) ≠ commonLabel P Q (.inr b)) :
    μ.jointMass P Q a b = 0 := by
  apply le_antisymm _ (μ.jointMass_nonneg P Q a b)
  apply le_of_not_gt
  intro hp
  exact h ((μ.reference_pos P Q a b).mp (μ.dominated P Q hp))

theorem common_reference_zero {a : Quotient P} {b : Quotient Q}
    (h : commonLabel P Q (.inl a) ≠ commonLabel P Q (.inr b)) :
    μ.reference P Q a b = 0 := by
  simp [reference, h]

variable (f : A → Quotient Q → ℝ) (s : Common P Q → A)

theorem common_predicted_value :
    (∑ a, μ.blockMass P a * μ.predictCommon P Q (f (s (commonLabel P Q (.inl a)))) a) =
      ∑ b, μ.blockMass Q b * f (s (commonLabel P Q (.inr b))) b := by
  simp only [μ.predictCommon_apply, mul_sum]
  calc
    _ = ∑ a, ∑ b, μ.reference P Q a b * f (s (commonLabel P Q (.inr b))) b := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      by_cases h : commonLabel P Q (.inl a) = commonLabel P Q (.inr b)
      · rw [h]
        have hn := (μ.block_pos P a).ne'
        field_simp
      · rw [μ.common_reference_zero P Q h]
        simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [← sum_mul, μ.common_reference_column]

theorem common_actual_value :
    (∑ a, μ.blockMass P a * μ.predict P Q (f (s (commonLabel P Q (.inl a)))) a) =
      ∑ b, μ.blockMass Q b * f (s (commonLabel P Q (.inr b))) b := by
  simp only [predict, LinearMap.coe_mk, AddHom.coe_mk, mul_sum]
  calc
    _ = ∑ a, ∑ b, μ.jointMass P Q a b * f (s (commonLabel P Q (.inr b))) b := by
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      by_cases h : commonLabel P Q (.inl a) = commonLabel P Q (.inr b)
      · rw [h]
        have hn := (μ.block_pos P a).ne'
        field_simp
      · rw [μ.common_joint_zero P Q h]
        simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [← sum_mul, μ.marginal_right]

theorem common_calibrated :
    (∑ a, μ.blockMass P a * μ.predictCommon P Q (f (s (commonLabel P Q (.inl a)))) a) =
      ∑ a, μ.blockMass P a * μ.predict P Q (f (s (commonLabel P Q (.inl a)))) a :=
  (μ.common_predicted_value P Q f s).trans (μ.common_actual_value P Q f s).symm

end STE.Operational.Shannon.Law
