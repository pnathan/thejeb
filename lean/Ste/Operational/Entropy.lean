import Ste.Operational.Literature.R02.Metric

/-!
# Entropy on observation classes

Finite pushforwards group the world law by observed values. On joint classes,
the logarithmic ratio compares their mass to the conditional product mass
at their left and right endpoints.
-/

noncomputable section

namespace STE.Operational.Shannon.Law

open scoped Classical
open Finset STE.Operational.Incidence

variable {Ω : Type*} [Fintype Ω] (μ : Law Ω) (P Q : Setoid Ω)

include μ in
theorem support_nonempty : Nonempty Ω := by
  by_contra h
  haveI : IsEmpty Ω := not_nonempty_iff.mp h
  simpa using μ.total

/-- The pushforward mass at an observed value is the sum over its fiber. -/
def pushMass {B : Type*} (f : Ω → B) (b : B) : ℝ :=
  ∑ x ∈ univ.filter (fun x => f x = b), μ.w x

theorem sum_push {B : Type*} [Fintype B] (f : Ω → B) (g : B → ℝ) :
    ∑ b, μ.pushMass f b * g b = ∑ x, μ.w x * g (f x) := by
  simp only [pushMass, sum_filter, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem pushMass_comp {B C : Type*} [Fintype B] [DecidableEq C] (f : Ω → B) (g : B → C) (c : C) :
    ∑ b ∈ univ.filter (fun b => g b = c), μ.pushMass f b = μ.pushMass (g ∘ f) c := by
  rw [sum_filter, pushMass, sum_filter]
  have h := μ.sum_push f (fun b => if g b = c then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  convert h using 1
  apply sum_congr rfl
  intro x _
  by_cases he : g (f x) = c <;> simp [he]

theorem pushMass_nonneg {B : Type*} (f : Ω → B) (b : B) : 0 ≤ μ.pushMass f b :=
  sum_nonneg fun x _ => (μ.pos x).le

theorem pushMass_pos_iff {B : Type*} (f : Ω → B) (b : B) :
    0 < μ.pushMass f b ↔ ∃ x, f x = b := by
  constructor
  · intro h
    by_contra hn
    have he : μ.pushMass f b = 0 := sum_eq_zero fun x hx =>
      (hn ⟨x, (mem_filter.mp hx).2⟩).elim
    exact h.ne' he
  · rintro ⟨x, hx⟩
    exact sum_pos (fun y _ => μ.pos y) ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩

/-- Probability mass of a class of the partition `P`. -/
def blockMass (P : Setoid Ω) : Quotient P → ℝ :=
  μ.pushMass (Quotient.mk P)

@[simp]
theorem blockMass_mk (x : Ω) : μ.blockMass P (Quotient.mk P x) = μ.mass P x := by
  unfold blockMass pushMass mass block
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => P.symm' (Quotient.exact h), fun h => Quotient.sound (P.symm' h)⟩

theorem block_pos (a : Quotient P) : 0 < μ.blockMass P a :=
  (μ.pushMass_pos_iff _ _).mpr (Quotient.exists_rep a)

theorem mass_total : ∑ a, μ.blockMass P a = 1 := by
  simpa only [blockMass, mul_one, μ.total] using μ.sum_push (Quotient.mk P) (fun _ => 1)

theorem entropy_mean : -∑ a, μ.blockMass P a * Real.log (μ.blockMass P a) = μ.H P := by
  simpa only [blockMass, H, ← μ.blockMass_mk P] using
    congrArg Neg.neg (μ.sum_push (Quotient.mk P) (fun a => Real.log (μ.blockMass P a)))

/-- The mass of an arbitrary pair of classes; missing cells have zero mass. -/
def jointMass (a : Quotient P) (b : Quotient Q) : ℝ :=
  μ.pushMass (fun x => (Quotient.mk P x, Quotient.mk Q x)) (a, b)

theorem jointMass_nonneg (a : Quotient P) (b : Quotient Q) : 0 ≤ μ.jointMass P Q a b :=
  μ.pushMass_nonneg _ _

theorem jointMass_pos_iff (a : Quotient P) (b : Quotient Q) :
    0 < μ.jointMass P Q a b ↔ Hit P Q a b := by
  rw [jointMass, pushMass_pos_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨Quotient.mk _ x, congrArg (Sum.inl ∘ Prod.fst) hx, congrArg (Sum.inr ∘ Prod.snd) hx⟩
  · rintro ⟨e, hl, hr⟩
    induction e using Quotient.ind with | _ x =>
    exact ⟨x, Prod.ext (Sum.inl.inj hl) (Sum.inr.inj hr)⟩

/-- Left endpoint of an occupied cell. -/
def leftBlock : Edge P Q → Quotient P := Setoid.map_of_le inf_le_left

/-- Right endpoint of an occupied cell. -/
def rightBlock : Edge P Q → Quotient Q := Setoid.map_of_le inf_le_right

/-- Common component of an occupied cell. -/
def commonBlock : Edge P Q → Common P Q :=
  Setoid.map_of_le (inf_le_left.trans le_sup_left)

theorem joint_hit (e : Edge P Q) :
    μ.jointMass P Q (leftBlock P Q e) (rightBlock P Q e) = μ.blockMass (P ⊓ Q) e := by
  induction e using Quotient.ind with | _ x =>
  unfold jointMass blockMass pushMass
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
  exact ⟨fun ⟨hP, hQ⟩ => Quotient.sound ⟨Quotient.exact hP, Quotient.exact hQ⟩,
    fun h => ⟨Quotient.sound (Quotient.exact h).1, Quotient.sound (Quotient.exact h).2⟩⟩

theorem marginal_left (a : Quotient P) : ∑ b, μ.jointMass P Q a b = μ.blockMass P a := by
  let f (x : Ω) := (Quotient.mk P x, Quotient.mk Q x)
  have h := μ.pushMass_comp f Prod.fst a
  have hf : (univ.filter fun p : Quotient P × Quotient Q => p.1 = a) = {a} ×ˢ univ := by
    ext ⟨x, y⟩
    simp [eq_comm]
  rw [hf, sum_product, sum_singleton] at h
  exact h

theorem marginal_right (b : Quotient Q) : ∑ a, μ.jointMass P Q a b = μ.blockMass Q b := by
  let f (x : Ω) := (Quotient.mk P x, Quotient.mk Q x)
  have h := μ.pushMass_comp f Prod.snd b
  have hf : (univ.filter fun p : Quotient P × Quotient Q => p.2 = b) = univ ×ˢ {b} := by
    ext ⟨x, y⟩
    simp [eq_comm]
  rw [hf, sum_product] at h
  simp only [sum_singleton] at h
  exact h

theorem component_mass_left (c : Common P Q) :
    ∑ a ∈ univ.filter (fun a : Quotient P => commonLabel P Q (.inl a) = c), μ.blockMass P a =
      μ.blockMass (P ⊔ Q) c :=
  μ.pushMass_comp (Quotient.mk P) (fun a => commonLabel P Q (.inl a)) c

theorem component_mass_right (c : Common P Q) :
    ∑ b ∈ univ.filter (fun b : Quotient Q => commonLabel P Q (.inr b) = c), μ.blockMass Q b =
      μ.blockMass (P ⊔ Q) c :=
  μ.pushMass_comp (Quotient.mk Q) (fun b => commonLabel P Q (.inr b)) c

/-- Logarithm of actual mass divided by conditional product mass on an occupied cell. -/
def logRatio (e : Edge P Q) : ℝ :=
  Real.log ((μ.blockMass (P ⊓ Q) e * μ.blockMass (P ⊔ Q) (commonBlock P Q e)) /
    (μ.blockMass P (leftBlock P Q e) * μ.blockMass Q (rightBlock P Q e)))

theorem logRatio_expand (e : Edge P Q) :
    μ.logRatio P Q e =
      Real.log (μ.blockMass (P ⊓ Q) e) + Real.log (μ.blockMass (P ⊔ Q) (commonBlock P Q e)) -
        (Real.log (μ.blockMass P (leftBlock P Q e)) +
          Real.log (μ.blockMass Q (rightBlock P Q e))) := by
  unfold logRatio
  rw [Real.log_div (mul_pos (μ.block_pos _ _) (μ.block_pos _ _)).ne'
    (mul_pos (μ.block_pos _ _) (μ.block_pos _ _)).ne',
    Real.log_mul (μ.block_pos _ _).ne' (μ.block_pos _ _).ne',
    Real.log_mul (μ.block_pos _ _).ne' (μ.block_pos _ _).ne']

@[simp]
theorem logRatio_mk (x : Ω) :
    μ.logRatio P Q (Quotient.mk (P ⊓ Q) x) = -Real.log (μ.ratio P Q x) := by
  unfold logRatio ratio
  change Real.log ((μ.blockMass _ (Quotient.mk _ x) * μ.blockMass _ (Quotient.mk _ x)) /
    (μ.blockMass P (Quotient.mk P x) * μ.blockMass Q (Quotient.mk Q x))) = _
  rw [blockMass_mk, blockMass_mk, blockMass_mk, blockMass_mk, ← Real.log_inv, inv_div]

/-- Conditional mutual information of the two observations given their common component. -/
def conditionalInfo : ℝ :=
  ∑ e, μ.blockMass (P ⊓ Q) e * μ.logRatio P Q e

theorem conditionalInfo_world :
    μ.conditionalInfo P Q = -∑ x, μ.w x * Real.log (μ.ratio P Q x) := by
  unfold conditionalInfo
  rw [blockMass, sum_push]
  simp only [logRatio_mk, mul_neg, sum_neg_distrib]

theorem conditional_entropy_mean :
    -∑ e : Edge P Q, μ.blockMass (P ⊓ Q) e *
      Real.log (μ.blockMass (P ⊓ Q) e / μ.blockMass P (leftBlock P Q e)) = μ.cond P Q := by
  rw [blockMass, sum_push]
  change -∑ x, μ.w x * Real.log
    (μ.blockMass (P ⊓ Q) (Quotient.mk (P ⊓ Q) x) / μ.blockMass P (Quotient.mk P x)) = _
  simp only [blockMass_mk, cond]

theorem entropy_slack :
    μ.H P + μ.H Q = μ.H (P ⊓ Q) + μ.H (P ⊔ Q) + μ.conditionalInfo P Q := by
  rw [conditionalInfo_world, log_ratio_mean]
  ring

theorem entropy_detour :
    μ.rho P (P ⊔ Q) + μ.rho (P ⊔ Q) Q = μ.rho P Q + 2 * μ.conditionalInfo P Q := by
  rw [rho_common_detour]
  linarith [μ.entropy_slack P Q]

/-- Product of the conditional marginals, weighted by the common component mass. -/
def reference (a : Quotient P) (b : Quotient Q) : ℝ :=
  if commonLabel P Q (.inl a) = commonLabel P Q (.inr b) then
    μ.blockMass P a * μ.blockMass Q b / μ.blockMass (P ⊔ Q) (commonLabel P Q (.inl a))
  else 0

theorem reference_nonneg (a : Quotient P) (b : Quotient Q) :
    0 ≤ μ.reference P Q a b := by
  unfold reference
  split
  · exact div_nonneg (mul_nonneg (μ.block_pos _ _).le (μ.block_pos _ _).le)
      (μ.block_pos _ _).le
  · exact le_rfl

theorem reference_pos (a : Quotient P) (b : Quotient Q) :
    0 < μ.reference P Q a b ↔ commonLabel P Q (.inl a) = commonLabel P Q (.inr b) := by
  unfold reference
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ =>
      div_pos (mul_pos (μ.block_pos _ _) (μ.block_pos _ _)) (μ.block_pos _ _)⟩
  · simp_all

theorem reference_row (a : Quotient P) :
    ∑ b, μ.reference P Q a b = μ.blockMass P a := by
  let c := commonLabel P Q (.inl a)
  calc
    _ = ∑ b ∈ univ.filter (fun b : Quotient Q => commonLabel P Q (.inr b) = c),
        (μ.blockMass P a / μ.blockMass (P ⊔ Q) c) * μ.blockMass Q b := by
      rw [sum_filter]
      apply sum_congr rfl
      intro b _
      unfold reference
      by_cases h : commonLabel P Q (.inr b) = c
      · rw [if_pos (show c = commonLabel P Q (.inr b) from h.symm), if_pos h]
        rw [div_mul_eq_mul_div]
      · rw [if_neg (show c ≠ commonLabel P Q (.inr b) from Ne.symm h), if_neg h]
    _ = μ.blockMass P a := by
      rw [← mul_sum, component_mass_right, div_mul_cancel₀ _ (μ.block_pos _ _).ne']

theorem reference_total :
    (∑ a, ∑ b, μ.reference P Q a b) = 1 ∧ (∑ a, ∑ b, μ.jointMass P Q a b) = 1 := by
  constructor
  · simp only [reference_row, mass_total]
  · simp only [marginal_left, mass_total]

end STE.Operational.Shannon.Law
