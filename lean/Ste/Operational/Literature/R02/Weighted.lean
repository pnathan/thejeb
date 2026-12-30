import Ste.Operational.Literature.R02.Entropy

/-!
# The real log-mass class and entropy equality

The incidence graph has one edge for each occupied joint block. Its
real coboundaries are sums of two vertex statistics (negate the left
potential). For full support inside each common component, reweighting
by the conditional product preserves both marginal laws. This gives a
second logarithm inequality in the opposite direction.
-/

noncomputable section
namespace STE.Operational.Shannon.Law

open scoped Classical
open Finset STE.Observation STE.Operational.Incidence

variable {Ω : Type*} [Fintype Ω] (μ : Law Ω) (P Q : Setoid Ω)

/-- Signed real differential on the same oriented incidence data as the counting result. -/
def realD : (Vertex P Q → ℝ) →ₗ[ℝ] (Edge P Q → ℝ) where
  toFun := (graph P Q).diff
  map_add' _ _ := funext fun _ => add_sub_add_comm _ _ _ _
  map_smul' c _ := funext fun _ => (smul_sub c _ _).symm

abbrev RealH1 := (Edge P Q → ℝ) ⧸ LinearMap.range (realD P Q)

def logJoint : Edge P Q → ℝ :=
  Quotient.lift (fun x => Real.log (μ.mass (P ⊓ Q) x))
    (fun _ _ h => congrArg Real.log (μ.mass_const _ h))

def logClass : RealH1 P Q := Submodule.Quotient.mk (μ.logJoint P Q)

theorem class_zero_iff : μ.logClass P Q = 0 ↔
    ∃ a b : Ω → ℝ, (∀ x y, P.r x y → a x = a y) ∧ (∀ x y, Q.r x y → b x = b y) ∧
      ∀ x, Real.log (μ.mass (P ⊓ Q) x) = a x + b x := by
  rw [logClass, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨fun x => -f (.inl (Quotient.mk P x)), fun x => f (.inr (Quotient.mk Q x)),
      fun _ _ h => by dsimp only; rw [Quotient.sound h], fun _ _ h => by dsimp only; rw [Quotient.sound h], ?_⟩
    intro x
    have h := (congrFun hf (Quotient.mk (P ⊓ Q) x)).symm
    exact h.trans (sub_eq_neg_add _ _)
  · rintro ⟨a,b,ha,hb,h⟩
    refine ⟨Sum.elim (Quotient.lift (fun x => -a x) (fun x y hxy => congrArg Neg.neg (ha x y hxy)))
      (Quotient.lift b hb), ?_⟩
    funext e
    induction e using Quotient.ind with
    | _ x =>
      change b x - -a x = Real.log (μ.mass (P ⊓ Q) x)
      rw [h, sub_neg_eq_add, add_comm]

theorem add_log_ratio (x : Ω) :
    Real.log (μ.ratio P Q x) =
      Real.log (μ.mass P x) + Real.log (μ.mass Q x) -
      (Real.log (μ.mass (P ⊓ Q) x) + Real.log (μ.mass (P ⊔ Q) x)) := by
  unfold ratio
  rw [Real.log_div (mul_pos (μ.mass_pos _ _) (μ.mass_pos _ _)).ne'
    (mul_pos (μ.mass_pos _ _) (μ.mass_pos _ _)).ne',
    Real.log_mul (μ.mass_pos _ _).ne' (μ.mass_pos _ _).ne',
    Real.log_mul (μ.mass_pos _ _).ne' (μ.mass_pos _ _).ne']

theorem class_of_ratio (h : ∀ x, μ.ratio P Q x = 1) : μ.logClass P Q = 0 := by
  apply (μ.class_zero_iff P Q).mpr
  refine ⟨fun x => Real.log (μ.mass P x) - Real.log (μ.mass (P ⊔ Q) x),
    fun x => Real.log (μ.mass Q x), ?_, ?_, ?_⟩
  · intro x y hxy
    dsimp only
    rw [μ.mass_const P hxy, μ.mass_const (P ⊔ Q) ((show P ≤ P ⊔ Q from le_sup_left) hxy)]
  · intro x y hxy
    dsimp only
    rw [μ.mass_const Q hxy]
  · intro x
    have he := μ.add_log_ratio P Q x
    rw [h, Real.log_one] at he
    linarith

/-- The conditional product measure sees exactly the right marginal on a
left block when that block meets every right block in its component. -/
theorem row_exact (y : Ω) :
    (∑ x ∈ block P y, μ.w x / μ.mass (P ⊓ Q) x * μ.mass Q x) = μ.mass (P ⊔ Q) y ↔
      ∀ z, (P ⊔ Q).r y z → Step P Q y z := by
  rw [μ.integrate_mass Q (block P y) (fun x => μ.w x / μ.mass (P ⊓ Q) x)]
  let t := fun z => μ.w z * (if ∃ u, P.r y u ∧ Q.r z u then (1 : ℝ) else 0)
  have he (z : Ω) : μ.w z *
      (∑ x ∈ (block P y).filter (Q.r z), μ.w x / μ.mass (P ⊓ Q) x) = t z := by
    rw [μ.joint_normalized]
  simp_rw [he]
  have rhs : μ.mass (P ⊔ Q) y = ∑ z, if (P ⊔ Q).r y z then μ.w z else 0 :=
    sum_filter _ _
  rw [rhs]
  have heq (z : Ω) : t z = if Step P Q y z then μ.w z else 0 := by
    have hs : (∃ u, P.r y u ∧ Q.r z u) ↔ Step P Q y z :=
      exists_congr (fun _ => and_congr_right (fun _ => ⟨Q.symm', Q.symm'⟩))
    simp [t, hs]
  simp_rw [heq]
  constructor
  · intro h z hz
    by_contra hn
    apply (ne_of_lt _ ) h
    apply sum_lt_sum
    · intro u _
      by_cases hu : Step P Q y u
      · rw [if_pos hu, if_pos (step_le_sup P Q hu)]
      · rw [if_neg hu]
        split
        · exact (μ.pos u).le
        · exact le_rfl
    · exact ⟨z, mem_univ _, by rw [if_neg hn, if_pos hz]; exact μ.pos z⟩
  · intro h
    exact sum_congr rfl (fun z _ => by
      rw [show Step P Q y z = (P ⊔ Q).r y z from propext ⟨step_le_sup P Q, h z⟩])

theorem full_of_ratio (h : ∀ x, μ.ratio P Q x = 1) : Full P Q := by
  apply (component_rectangle P Q).mpr
  intro y
  apply (μ.row_exact P Q y).mp
  calc
    _ = ∑ x ∈ block P y, μ.w x * (μ.mass (P ⊔ Q) y / μ.mass P y) := by
      apply sum_congr rfl
      intro x hx
      have hy := (mem_block P).mp hx
      rw [μ.mass_const P hy, μ.mass_const (P ⊔ Q) ((show P ≤ P ⊔ Q from le_sup_left) hy)]
      have hj := (div_eq_one_iff_eq (mul_pos (μ.mass_pos (P ⊓ Q) x)
        (μ.mass_pos (P ⊔ Q) x)).ne').mp (h x)
      have hp := μ.mass_pos P x
      have hm := μ.mass_pos (P ⊓ Q) x
      field_simp
      nlinarith [congrArg (fun t => μ.w x * t) hj]
    _ = _ := by
      rw [← sum_mul]
      exact mul_div_cancel₀ _ (μ.mass_pos P y).ne'

theorem tilt_left (hf : Full P Q) (f : Ω → ℝ)
    (hc : ∀ x y, P.r x y → f x = f y) :
    ∑ x, μ.w x * μ.ratio P Q x * f x = ∑ x, μ.w x * f x := by
  let g := fun x => μ.w x / μ.mass (P ⊓ Q) x * μ.mass Q x *
    ((μ.mass (P ⊔ Q) x)⁻¹ * f x)
  calc
    _ = ∑ x, g x * μ.mass P x := by
      apply sum_congr rfl
      intro x _
      dsimp [g, ratio]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [μ.integrate_mass P univ g]
      apply sum_congr rfl
      intro y _
      congr 1
      change ∑ x ∈ block P y, g x = f y
      calc
        _ = (∑ x ∈ block P y, μ.w x / μ.mass (P ⊓ Q) x * μ.mass Q x) *
            ((μ.mass (P ⊔ Q) y)⁻¹ * f y) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro x hx
          have h := (mem_block P).mp hx
          rw [hc y x h, μ.mass_const _ ((show P ≤ P ⊔ Q from le_sup_left) h)]
        _ = _ := by
          rw [(μ.row_exact P Q y).mpr ((component_rectangle P Q).mp hf y),
            ← mul_assoc, mul_inv_cancel₀ (μ.mass_pos _ _).ne', one_mul]

theorem tilt_right (hf : Full P Q) (f : Ω → ℝ)
    (hc : ∀ x y, Q.r x y → f x = f y) :
    ∑ x, μ.w x * μ.ratio P Q x * f x = ∑ x, μ.w x * f x := by
  have hs : Full Q P := (component_rectangle Q P).mpr (by
    intro x y h
    rw [sup_comm] at h
    exact (commute_of_full P Q hf x y).mp ((component_rectangle P Q).mp hf x y h))
  have swap (x : Ω) : μ.ratio P Q x = μ.ratio Q P x := by
    unfold ratio
    rw [inf_comm, sup_comm, mul_comm (μ.mass P x)]
  simp_rw [swap]
  exact μ.tilt_left Q P hs f hc

theorem tilt_log (hf : Full P Q) (hz : μ.logClass P Q = 0) :
    ∑ x, μ.w x * μ.ratio P Q x * Real.log (μ.ratio P Q x) =
    ∑ x, μ.w x * Real.log (μ.ratio P Q x) := by
  obtain ⟨a,b,ha,hb,he⟩ := (μ.class_zero_iff P Q).mp hz
  let f := fun x => Real.log (μ.mass P x) - a x - Real.log (μ.mass (P ⊔ Q) x)
  let g := fun x => Real.log (μ.mass Q x) - b x
  have splitLog (x : Ω) : Real.log (μ.ratio P Q x) = f x + g x := by
    dsimp [f, g]
    rw [μ.add_log_ratio, he]
    ring
  have h₁ : ∀ x y, P.r x y → f x = f y := by
    intro x y h
    dsimp [f]
    rw [μ.mass_const P h, ha x y h, μ.mass_const _ ((show P ≤ P ⊔ Q from le_sup_left) h)]
  have h₂ : ∀ x y, Q.r x y → g x = g y := by
    intro x y h
    dsimp [g]
    rw [μ.mass_const Q h, hb x y h]
  simp only [splitLog, mul_add, sum_add_distrib, μ.tilt_left P Q hf f h₁, μ.tilt_right P Q hf g h₂]

theorem equality_of_full_class (hf : Full P Q) (hz : μ.logClass P Q = 0) :
    μ.H (P ⊓ Q) + μ.H (P ⊔ Q) = μ.H P + μ.H Q := by
  apply le_antisymm (μ.submodular P Q)
  rw [← sub_nonneg, ← μ.log_ratio_mean, ← μ.tilt_log P Q hf hz]
  have h (x : Ω) : μ.w x * μ.ratio P Q x - μ.w x ≤
      μ.w x * μ.ratio P Q x * Real.log (μ.ratio P Q x) := by
    have hp := μ.ratio_pos P Q x
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hi
    have hh := mul_le_mul_of_nonneg_left hi (mul_pos (μ.pos x) hp).le
    rw [mul_sub, mul_one, mul_assoc (μ.w x) _ (μ.ratio P Q x)⁻¹, mul_inv_cancel₀ hp.ne',
      mul_one, mul_neg] at hh
    linarith
  refine le_trans ?_ (sum_le_sum (fun x _ => h x))
  have mass_eq := μ.tilt_left P Q hf (fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one] at mass_eq
  rw [sum_sub_distrib, mass_eq, sub_self]

/-- The entropy equality requires both rectangular support within components
and the vanishing of a distinguished class on occupied edges. -/
theorem information_bridge :
    μ.H (P ⊓ Q) + μ.H (P ⊔ Q) = μ.H P + μ.H Q ↔ Full P Q ∧ μ.logClass P Q = 0 := by
  refine ⟨fun h => ?_, fun ⟨hf,hz⟩ => μ.equality_of_full_class P Q hf hz⟩
  have he := (μ.equality_iff P Q).mp h
  exact ⟨μ.full_of_ratio P Q he, μ.class_of_ratio P Q he⟩

theorem STE_entropy_bridge {V : Type*} {A : V → Type*}
    (T : Set (∀ v, A v)) [Fintype T] (ν : Law T) (U W : Set V) :
    PairGlues T U W ∧ ν.logClass (obs T U) (obs T W) = 0 ↔
      obs T U ⊔ obs T W = obs T (U ∩ W) ∧
      ν.H (obs T (U ∪ W)) + ν.H (obs T U ⊔ obs T W) = ν.H (obs T U) + ν.H (obs T W) := by
  rw [glue_support, obs_union, ν.information_bridge, and_assoc]

end STE.Operational.Shannon.Law
