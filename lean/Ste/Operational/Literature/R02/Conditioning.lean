import Ste.Operational.Literature.R02.Entropy

/-! Conditioning on actual blocks of a finite strictly positive law. -/
noncomputable section
namespace STE.Operational.Shannon.Law
open scoped Classical
open Finset
variable {Ω : Type*} [Fintype Ω] (μ : Law Ω) (P Q R : Setoid Ω)

abbrev Fiber (P : Setoid Ω) (a : Ω) := {x // P.r a x}

def fiberLaw (a : Ω) : Law (Fiber P a) where
  w x := μ.w x.val / μ.mass P a
  pos x := div_pos (μ.pos x.val) (μ.mass_pos P a)
  total := by
    rw [← Finset.sum_subtype (block P a) (fun x => mem_block P) (fun x => μ.w x / μ.mass P a)]
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (μ.mass_pos P a).ne'

def fiberObserver (a : Ω) : Setoid (Fiber P a) := Setoid.comap Subtype.val Q

/-- The Q classes inside a P block inject into the global Q classes. -/
def fiberClass (a : Ω) : Quotient (fiberObserver P Q a) → Quotient Q :=
  Quotient.map Subtype.val (fun _ _ h => h)

omit [Fintype Ω] in
theorem fiberClass_injective (a : Ω) : Function.Injective (fiberClass P Q a) := by
  intro x y
  induction x using Quotient.ind with | _ x =>
  induction y using Quotient.ind with | _ y =>
  intro h
  change Quotient.mk Q x.val = Quotient.mk Q y.val at h
  have hq : Q.r x.val y.val := Quotient.exact h
  apply Quotient.sound
  exact hq

omit [Fintype Ω] in
theorem fiberClass_image (a : Ω) (b : Quotient Q) :
    (∃ c, fiberClass P Q a c = b) ↔ ∃ x, P.r a x ∧ Quotient.mk Q x = b := by
  constructor
  · rintro ⟨c, hc⟩
    induction c using Quotient.ind with | _ x => exact ⟨x.val, x.property, hc⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Quotient.mk _ ⟨x, hx⟩, rfl⟩

theorem fiberMass (a : Ω) (x : Fiber P a) :
    (μ.fiberLaw P a).mass (fiberObserver P Q a) x =
      μ.mass (P ⊓ Q) x.val / μ.mass P a := by
  change (∑ y ∈ block (fiberObserver P Q a) x, μ.w y.val / μ.mass P a) = _
  unfold block
  rw [sum_filter]
  change (∑ y : Fiber P a, if Q.r x.val y.val then μ.w y.val / μ.mass P a else 0) = _
  rw [← Finset.sum_subtype (block P a) (fun x => mem_block P)
    (fun y => if Q.r x.val y then μ.w y / μ.mass P a else 0)]
  rw [← sum_filter]
  have he : (block P a).filter (Q.r x.val) = block (P ⊓ Q) x.val := by
    ext y
    simp only [mem_filter, mem_block]
    exact and_congr_left (fun _ => Iff.rfl) |>.trans (by
      constructor
      · rintro ⟨hp,hq⟩
        exact ⟨P.trans' (P.symm' x.property) hp, hq⟩
      · rintro ⟨hp,hq⟩
        exact ⟨P.trans' x.property hp, hq⟩)
  rw [he]
  simp only [div_eq_mul_inv, ← sum_mul, mass]

def conditionalMean : ℝ := ∑ a, μ.w a * (μ.fiberLaw P a).H (fiberObserver P Q a)

/-- The average of conditional expectations over worlds is the original expectation. -/
theorem fiberExpect (f : Ω → ℝ) :
    (∑ a, μ.w a * ∑ x : Fiber P a, (μ.fiberLaw P a).w x * f x.val) =
      ∑ x, μ.w x * f x := by
  have inner (a : Ω) :
      (∑ x : Fiber P a, (μ.fiberLaw P a).w x * f x.val) =
        (∑ x ∈ block P a, μ.w x * f x) / μ.mass P a := by
    change (∑ x : Fiber P a, (μ.w x.val / μ.mass P a) * f x.val) = _
    rw [← Finset.sum_subtype (block P a) (fun x => mem_block P)
      (fun x => (μ.w x / μ.mass P a) * f x)]
    simp only [div_eq_mul_inv]
    rw [sum_mul]
    apply sum_congr rfl
    intro x _
    ring
  simp_rw [inner]
  let g : Ω → ℝ := fun a => μ.w a / μ.mass P a
  calc
    _ = ∑ a, (g a * ∑ x ∈ block P a, μ.w x * f x) := by
      apply sum_congr rfl
      intro a _
      dsimp [g]
      ring
    _ = ∑ x, μ.w x * f x * ∑ a ∈ block P x, g a := by
      simp only [block, sum_filter, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro a _
      rw [show P.r a x = P.r x a from propext ⟨P.symm', P.symm'⟩]
      split_ifs <;> ring
    _ = ∑ x, μ.w x * f x := by
      apply sum_congr rfl
      intro x _
      have h : ∑ a ∈ block P x, g a = 1 := by
        calc
          _ = ∑ a ∈ block P x, μ.w a / μ.mass P x := by
            apply sum_congr rfl
            intro a ha
            dsimp [g]
            rw [← μ.mass_const P ((mem_block P).mp ha)]
          _ = 1 := by
            simp only [div_eq_mul_inv, ← sum_mul]
            exact mul_inv_cancel₀ (μ.mass_pos P x).ne'
      rw [h, mul_one]

theorem conditionalMean_eq_cond : μ.conditionalMean P Q = μ.cond P Q := by
  unfold conditionalMean cond
  have h := μ.fiberExpect P (fun x => -Real.log (μ.mass (P ⊓ Q) x / μ.mass P x))
  convert h using 1
  · apply sum_congr rfl
    intro a _
    unfold H
    rw [← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro x _
    rw [μ.fiberMass P Q a x]
    have hm := μ.mass_const P x.property
    rw [hm]
    ring
  · simp only [mul_neg, sum_neg_distrib]

theorem conditionalLog : μ.conditionalMean P Q =
    -∑ x, μ.w x * Real.log (μ.mass (P ⊓ Q) x / μ.mass P x) :=
  μ.conditionalMean_eq_cond P Q

theorem conditional_chain_rule : μ.H (P ⊓ Q) = μ.H P + μ.conditionalMean P Q := by
  rw [μ.conditionalMean_eq_cond P Q]
  exact μ.chain_rule P Q

theorem degreeOne : μ.cond P Q - μ.H (P ⊓ Q) + μ.H P = 0 := by
  linarith [μ.chain_rule P Q]

theorem conditioningIdentity : μ.cond P Q + μ.cond (P ⊓ Q) R = μ.cond P (Q ⊓ R) := by
  have h1 := μ.chain_rule P Q
  have h2 := μ.chain_rule (P ⊓ Q) R
  have h3 := μ.chain_rule P (Q ⊓ R)
  rw [inf_assoc] at h2
  linarith

def mutualInformation : ℝ := μ.H P + μ.H Q - (μ.H (P ⊓ Q) + μ.H (P ⊔ Q))

theorem informationDrop : μ.mutualInformation P Q = μ.cond (P ⊔ Q) Q - μ.cond P Q := by
  unfold mutualInformation
  have h1 := μ.chain_rule P Q
  have h2 := μ.chain_rule (P ⊔ Q) Q
  rw [inf_eq_right.mpr (show Q ≤ P ⊔ Q from le_sup_right)] at h2
  linarith

end STE.Operational.Shannon.Law
