import Ste.Operational.Synthesis
import Ste.Operational.EntropyEquality

/-!
# When is the common label enough for prediction?

Finite strictly positive laws. The input is any real payoff on Q outcomes.
The two linear maps condition respectively on the P outcome and on its common
component with Q. This compares the zero case relevant to Yu's conditional
correlation criterion, without assuming a singular-value characterization.
-/

noncomputable section

namespace STE.Operational.Shannon.Law

open Finset STE.Operational.Incidence
open scoped Classical

variable {Ω : Type*} [Fintype Ω] (μ : Law Ω) (P Q : Setoid Ω)

/-- Expected payoff on Q given one P outcome. -/
def predict : (Quotient Q → ℝ) →ₗ[ℝ] (Quotient P → ℝ) where
  toFun f a := ∑ b, μ.jointMass P Q a b / μ.blockMass P a * f b
  map_add' f g := by ext a; simp [mul_add, sum_add_distrib]
  map_smul' c f := by ext a; simp [mul_sum, mul_left_comm]

theorem predict_const (c : ℝ) :
    μ.predict P Q (fun _ => c) = fun _ => c := by
  funext a
  change (∑ b, μ.jointMass P Q a b / μ.blockMass P a * c) = c
  simp only [div_eq_mul_inv]
  rw [← sum_mul, ← sum_mul, μ.marginal_left, mul_inv_cancel₀ (μ.block_pos _ _).ne', one_mul]

theorem jointMass_swap (a : Quotient P) (b : Quotient Q) :
    μ.jointMass P Q a b = μ.jointMass Q P b a := by
  unfold jointMass pushMass
  congr 1
  ext x
  simp only [mem_filter, Prod.mk.injEq, mem_univ, true_and, and_comm]

/-- Reversing the readings gives the adjoint for their probability-weighted pairings. -/
theorem predict_adjoint (f : Quotient Q → ℝ) (g : Quotient P → ℝ) :
    ∑ a, μ.blockMass P a * (μ.predict P Q f a * g a) =
      ∑ b, μ.blockMass Q b * (f b * μ.predict Q P g b) := by
  simp only [predict, LinearMap.coe_mk, AddHom.coe_mk, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  rw [μ.jointMass_swap P Q]
  have hp := (μ.block_pos P a).ne'
  have hq := (μ.block_pos Q b).ne'
  field_simp

/-- Average over Q outcomes in the common component containing the P outcome. -/
def predictCommon : (Quotient Q → ℝ) →ₗ[ℝ] (Quotient P → ℝ) where
  toFun f a := ∑ b ∈ univ.filter (fun b : Quotient Q =>
      commonLabel P Q (.inl a) = commonLabel P Q (.inr b)),
    μ.blockMass Q b / μ.blockMass (P ⊔ Q) (commonLabel P Q (.inl a)) * f b
  map_add' f g := by ext a; simp [mul_add, sum_add_distrib]
  map_smul' c f := by ext a; simp [mul_sum, mul_left_comm]

theorem predictCommon_apply (f : Quotient Q → ℝ) (a : Quotient P) :
    μ.predictCommon P Q f a = ∑ b, μ.reference P Q a b / μ.blockMass P a * f b := by
  change (∑ _ ∈ _, _) = _
  rw [sum_filter]
  apply sum_congr rfl
  intro b _
  unfold reference
  split
  · have h := (μ.block_pos P a).ne'
    field_simp
  · simp

/-- Single-outcome indicators already separate the conditional distributions. -/
theorem predict_eq_iff_info :
    μ.predict P Q = μ.predictCommon P Q ↔ μ.conditionalInfo P Q = 0 := by
  rw [μ.info_zero]
  constructor
  · intro h a b
    let f : Quotient Q → ℝ := fun x => if x = b then 1 else 0
    have e := congrArg (fun T : (Quotient Q → ℝ) →ₗ[ℝ] (Quotient P → ℝ) => T f a) h
    change μ.predict P Q f a = μ.predictCommon P Q f a at e
    rw [μ.predictCommon_apply] at e
    have he : μ.jointMass P Q a b / μ.blockMass P a =
        μ.reference P Q a b / μ.blockMass P a := by simpa [predict, f] using e
    exact (div_left_inj' (μ.block_pos P a).ne').mp he
  · intro h
    apply LinearMap.ext
    intro f
    funext a
    rw [μ.predictCommon_apply]
    simp [predict, h]

theorem predict_eq_iff_class :
    μ.predict P Q = μ.predictCommon P Q ↔ Full P Q ∧ μ.logClass P Q = 0 := by
  rw [μ.predict_eq_iff_info, μ.conditional_info_bridge]

theorem predict_eq_iff_entropy :
    μ.predict P Q = μ.predictCommon P Q ↔
      μ.H (P ⊓ Q) + μ.H (P ⊔ Q) = μ.H P + μ.H Q := by
  rw [μ.predict_eq_iff_class, μ.information_bridge]

end STE.Operational.Shannon.Law
