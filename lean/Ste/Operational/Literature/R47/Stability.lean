import Ste.Operational.Literature.R47.Variation
import Ste.Operational.Literature.R47.Scalar

/-!
# From Shannon lattice slack to local prediction error

Loss is accounted for in nats. Each cell contributes its probability times
its conditional relative entropy. Missing joint outcomes are retained.
-/
noncomputable section
namespace STE.Operational.Shannon.Law
open Finset
open scoped Classical

private theorem sum_sq_bound {ι : Type*} [Fintype ι] (d x y : ι → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (h : ∀ i, d i ^ 2 ≤ x i * y i) :
    (∑ i, d i)^2 ≤ (∑ i, x i) * ∑ i, y i := by
  have hle : ∑ i, d i ≤ ∑ i, Real.sqrt (x i) * Real.sqrt (y i) := by
    apply sum_le_sum
    intro i _
    rw [← Real.sqrt_mul (hx i)]
    exact Real.le_sqrt_of_sq_le (h i)
  refine (pow_le_pow_left₀ (sum_nonneg fun i _ => hd i) hle 2).trans ?_
  simpa only [Real.sq_sqrt (hx _), Real.sq_sqrt (hy _)] using
    sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (x i)) (fun i => Real.sqrt (y i))

variable {Ω : Type*} [Fintype Ω] (μ : Law Ω) (P Q : Setoid Ω)

/-- Contribution of a P outcome to the entropy defect of the lattice square. -/
def rowLoss (a : Quotient P) : ℝ :=
  ∑ b, loss (μ.jointMass P Q a b) (μ.reference P Q a b)

theorem rowLoss_nonneg (a : Quotient P) : 0 ≤ μ.rowLoss P Q a :=
  sum_nonneg fun b _ => loss_nonneg (μ.jointMass_nonneg P Q a b)
    (μ.reference_nonneg P Q a b) (μ.dominated P Q)

theorem rowLoss_sum : ∑ a, μ.rowLoss P Q a = μ.conditionalInfo P Q :=
  (μ.info_loss P Q).symm

/-- Pinsker's inequality at one P outcome, weighted by the mass of that outcome. -/
theorem row_pinsker (a : Quotient P) :
    2 * μ.blockMass P a * μ.rowTV P Q a ^ 2 ≤ μ.rowLoss P Q a := by
  let u := μ.jointMass P Q a
  let v := μ.reference P Q a
  have hu : ∀ b, 0 ≤ u b := μ.jointMass_nonneg P Q a
  have hv : ∀ b, 0 ≤ v b := μ.reference_nonneg P Q a
  have hl : ∀ b, 0 ≤ loss (u b) (v b) :=
    fun b => loss_nonneg (hu b) (hv b) (μ.dominated P Q)
  have hs := sum_sq_bound (fun b => |u b - v b|) (fun b => u b + 2 * v b)
    (fun b => 2 / 3 * loss (u b) (v b)) (fun _ => abs_nonneg _)
    (fun b => add_nonneg (hu b) (mul_nonneg (by norm_num) (hv b)))
    (fun b => mul_nonneg (by norm_num) (hl b)) (by
      intro b
      rw [sq_abs]
      linarith only [loss_pinsker (hu b) (hv b) (μ.dominated P Q)])
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, show ∑ b, u b = μ.blockMass P a from
    μ.marginal_left P Q a, show ∑ b, v b = μ.blockMass P a from μ.reference_row P Q a] at hs
  have hp := μ.block_pos P a
  unfold rowTV rowLoss
  field_simp
  linarith only [hs]

theorem tv_energy :
    ∑ a, μ.blockMass P a * μ.rowTV P Q a ^ 2 ≤ μ.conditionalInfo P Q / 2 := by
  rw [← μ.rowLoss_sum, div_eq_mul_inv, sum_mul]
  exact sum_le_sum fun a _ => by linarith only [μ.row_pinsker P Q a]

theorem tv_average :
    ∑ a, μ.blockMass P a * μ.rowTV P Q a ≤ Real.sqrt (μ.conditionalInfo P Q / 2) := by
  have hm (a : Quotient P) := (μ.block_pos P a).le
  have h := sum_sq_bound (fun a => μ.blockMass P a * μ.rowTV P Q a)
    (μ.blockMass P) (fun a => μ.blockMass P a * μ.rowTV P Q a ^ 2)
    (fun a => mul_nonneg (hm a) (μ.rowTV_nonneg P Q a)) hm
    (fun a => mul_nonneg (hm a) (sq_nonneg _)) (fun a => by ring_nf; exact le_rfl)
  rw [μ.mass_total, one_mul] at h
  exact Real.le_sqrt_of_sq_le (h.trans (μ.tv_energy P Q))

theorem payoff_energy (f : Quotient P → Quotient Q → ℝ)
    (hf : ∀ a b, f a b ∈ Set.Icc (0 : ℝ) 1) :
    ∑ a, μ.blockMass P a * (μ.predict P Q (f a) a - μ.predictCommon P Q (f a) a)^2 ≤
      μ.conditionalInfo P Q / 2 := by
  refine le_trans (sum_le_sum fun a _ => ?_) (μ.tv_energy P Q)
  exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((μ.predict_gap_le_tv P Q a _ (hf a)).trans
    (le_abs_self _))) (μ.block_pos P a).le

/-- A simultaneous certificate outside a set of bounded probability.
The witness payoff can be different in every failing cell. -/
theorem bad_mass (ε : ℝ) (hε : 0 ≤ ε) (bad : Finset (Quotient P))
    (hbad : ∀ a ∈ bad, ε ≤ μ.rowTV P Q a) :
    (∑ a ∈ bad, μ.blockMass P a) * ε^2 ≤ μ.conditionalInfo P Q / 2 := by
  rw [sum_mul]
  refine le_trans ?_ (μ.tv_energy P Q)
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := bad) (fun a =>
    mul_nonneg (μ.block_pos P a).le (sq_nonneg (μ.rowTV P Q a))))
  exact sum_le_sum fun a ha =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε (hbad a ha) 2) (μ.block_pos P a).le

end STE.Operational.Shannon.Law
