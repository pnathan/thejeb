import Ste.Operational.Literature.R47.Value
import Ste.Operational.Literature.R47.Reversal

/-!
# Binary decision problems detect the incidence obstruction

One bounded binary decision problem suffices to expose a positive local
discrepancy even when performance is scored in expectation over all worlds.
The common policy must choose the same action on each connected component.
-/
noncomputable section
namespace STE.Operational.Shannon.Law
open Finset STE.Operational.Incidence
open scoped Classical
variable {Ω : Type*} [Fintype Ω] (μ : Law Ω) (P Q : Setoid Ω)

def commonMean (f : Quotient Q → ℝ) (c : Common P Q) : ℝ :=
  ∑ b ∈ univ.filter (fun b : Quotient Q => c = commonLabel P Q (.inr b)),
    μ.blockMass Q b / μ.blockMass (P ⊔ Q) c * f b

theorem commonMean_apply (f : Quotient Q → ℝ) (a : Quotient P) :
    μ.commonMean P Q f (commonLabel P Q (.inl a)) = μ.predictCommon P Q f a := rfl

variable (f : Bool → Quotient Q → ℝ)

def binaryCommon (c : Common P Q) : Bool :=
  decide (μ.commonMean P Q (f false) c ≤ μ.commonMean P Q (f true) c)

theorem binaryCommon_best (a : Quotient P) (i : Bool) :
    μ.predictCommon P Q (f i) a ≤
      μ.predictCommon P Q (f (μ.binaryCommon P Q f (commonLabel P Q (.inl a)))) a := by
  unfold binaryCommon
  simp only [μ.commonMean_apply]
  by_cases h : μ.predictCommon P Q (f false) a ≤ μ.predictCommon P Q (f true) a
  · cases i <;> simp [h]
  · cases i <;> simp [h, (lt_of_not_ge h).le]

theorem binaryCommon_dominates (s : Common P Q → Bool) :
    μ.policyValue P Q f (fun a => s (commonLabel P Q (.inl a))) ≤
      μ.policyValue P Q f (fun a => μ.binaryCommon P Q f (commonLabel P Q (.inl a))) := by
  unfold policyValue
  rw [← μ.common_calibrated P Q f s, ← μ.common_calibrated P Q f (μ.binaryCommon P Q f)]
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
    (μ.binaryCommon_best P Q f a _) (μ.block_pos P a).le

/-- A positive local discrepancy supplies one fixed two-action problem and
one policy on P that beats every policy on the common label. -/
theorem binary_gain_witness (a : Quotient P) (ha : 0 < μ.rowTV P Q a) :
    ∃ (g : Bool → Quotient Q → ℝ) (π : Quotient P → Bool),
      (∀ i b, g i b ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ s : Common P Q → Bool, μ.blockMass P a * (μ.rowTV P Q a / 2) ≤
        μ.policyValue P Q g π - μ.policyValue P Q g (fun x => s (commonLabel P Q (.inl x))) := by
  obtain ⟨u, c, hu, hc, hpos, hcoarse, hfine⟩ := μ.two_action_reversal P Q a ha
  let g : Bool → Quotient Q → ℝ := fun i => if i then u else fun _ => c
  let σ := fun x => μ.binaryCommon P Q g (commonLabel P Q (.inl x))
  have haσ : σ a = false := by
    have hlt : ¬ μ.predictCommon P Q (fun _ => c) a ≤ μ.predictCommon P Q u a := by
      linarith only [hcoarse, hpos]
    simp [σ, binaryCommon, g, μ.commonMean_apply, hlt]
  let π := fun x => if x = a then true else σ x
  refine ⟨g, π, ?_, ?_⟩
  · intro i b
    cases i
    · exact hc
    · exact hu b
  intro s
  refine le_trans ?_ (sub_le_sub_left (μ.binaryCommon_dominates P Q g s) (μ.policyValue P Q g π))
  change _ ≤ μ.policyValue P Q g π - μ.policyValue P Q g σ
  unfold policyValue
  rw [← sum_sub_distrib, sum_eq_single a]
  · rw [haσ, show π a = true from if_pos rfl, ← mul_sub]
    exact le_of_eq (congrArg (μ.blockMass P a * ·) hfine.symm)
  · intro x _ hxa
    simp [π, hxa]
  · simp

/-- Operational sufficiency for every bounded binary decision problem,
with the policy on the common component chosen before its competitor. -/
def binarySufficient : Prop :=
  ∀ g : Bool → Quotient Q → ℝ, (∀ i b, g i b ∈ Set.Icc (0 : ℝ) 1) →
    ∃ s : Common P Q → Bool, ∀ π : Quotient P → Bool,
      μ.policyValue P Q g π ≤ μ.policyValue P Q g (fun a => s (commonLabel P Q (.inl a)))

theorem binarySufficient_iff_class :
    μ.binarySufficient P Q ↔ Full P Q ∧ μ.logClass P Q = 0 := by
  constructor
  · intro h
    apply (μ.tv_zero_iff_class P Q).mp
    intro a
    by_contra hne
    have hp := lt_of_le_of_ne (μ.rowTV_nonneg P Q a) (Ne.symm hne)
    obtain ⟨g, π, hg, hπ⟩ := μ.binary_gain_witness P Q a hp
    obtain ⟨s, hs⟩ := h g hg
    exact (not_lt.mpr (hs π)) (sub_pos.mp
      ((mul_pos (μ.block_pos P a) (half_pos hp)).trans_le (hπ s)))
  · intro h g hg
    refine ⟨μ.binaryCommon P Q g, fun π => ?_⟩
    have he := (μ.conditional_info_bridge P Q).mpr h
    have hgain := μ.policy_gain_le_info P Q g hg π _ (μ.binaryCommon_best P Q g)
    rw [he, zero_div, Real.sqrt_zero] at hgain
    exact sub_nonpos.mp hgain

theorem binarySufficient_iff_entropy :
    μ.binarySufficient P Q ↔ μ.H (P ⊓ Q) + μ.H (P ⊔ Q) = μ.H P + μ.H Q := by
  rw [μ.binarySufficient_iff_class, μ.information_bridge]

end STE.Operational.Shannon.Law
