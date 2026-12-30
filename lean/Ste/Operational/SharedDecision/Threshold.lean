import Ste.Operational.SharedDecision.Quadrature
import Ste.Operational.SharedDecision.Transpose

/-! # A single sure payoff for a fixed score across all common components -/
noncomputable section
namespace STE.Operational.SharedDecision.Model
open Finset Shannon Incidence
open scoped Classical
variable (M : Model)

def task (h : M.B → ℝ) (t : ℝ) (i : Bool) : M.B → ℝ :=
  if i then fun _ => t else h

def knots (h : M.B → ℝ) : Finset ℝ :=
  univ.image (M.fine h) ∪ univ.image (M.coarse h)

def energy (h : M.B → ℝ) : ℝ :=
  ∑ a, M.law.blockMass M.P a * (M.changeMap h a)^2

theorem cross_moment (h : M.B → ℝ) :
    (∑ a, M.law.blockMass M.P a * (M.coarse h a * M.coarse h a)) =
      ∑ a, M.law.blockMass M.P a * (M.coarse h a * M.fine h a) := by
  have eq := M.law.common_calibrated M.P M.Q (fun (z : ℝ) => z • M.liftScore h)
    (M.law.commonMean M.P M.Q (M.liftScore h))
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, Law.commonMean_apply] at eq
  exact eq

theorem value_task (h : M.B → ℝ) :
    (fun t => M.value (M.task h t)) =
      (∑ a, M.law.blockMass M.P a • (fun t => max (M.fine h a) t)) -
      ∑ a, M.law.blockMass M.P a • (fun t => max (M.coarse h a) t) := by
  funext t
  have e : M.fine (M.task h t true) = fun _ => t := M.law.predict_const M.P M.Q t
  have e' : M.coarse (M.task h t true) = fun _ => t := M.law.predictCommon_const M.P M.Q t
  rw [value_eq_max, e, e']
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

private theorem unit_hinge (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    primitive x 1 - primitive x 0 = (1 + x^2) / 2 := by
  unfold primitive
  rw [max_eq_left (sub_nonneg.mpr hx.2), max_eq_right (sub_nonpos.mpr hx.1)]
  ring

/-- Exact threshold average for any quadrature integrating the required hinges. -/
theorem threshold_average (h : M.B → ℝ) (hh : ∀ b, h b ∈ Set.Icc (0 : ℝ) 1)
    (A : (ℝ → ℝ) →ₗ[ℝ] ℝ)
    (he : ∀ x ∈ M.knots h, A (fun t => max x t) = primitive x 1 - primitive x 0) :
    A (fun t => M.value (M.task h t)) = M.energy h / 2 := by
  have hf (a : Quotient M.P) : A (fun t => max (M.fine h a) t) = (1 + (M.fine h a)^2)/2 :=
    (he _ (mem_union_left _ (mem_image_of_mem _ (mem_univ a)))).trans
      (unit_hinge _ (M.law.predict_mem_unit M.P M.Q a (M.liftScore h) (fun y => hh (M.label y))))
  have hc (a : Quotient M.P) : A (fun t => max (M.coarse h a) t) = (1 + (M.coarse h a)^2)/2 :=
    (he _ (mem_union_right _ (mem_image_of_mem _ (mem_univ a)))).trans
      (unit_hinge _ (M.law.predictCommon_mem_unit M.P M.Q a (M.liftScore h)
        (fun y => hh (M.label y))))
  rw [value_task, map_sub]
  simp only [map_sum, map_smul, smul_eq_mul, hf, hc]
  have cross := (M.cross_moment h).symm
  rw [← sub_eq_zero] at cross
  unfold energy
  rw [← sub_eq_zero, ← sum_sub_distrib, div_eq_mul_inv (∑ a, M.law.blockMass M.P a * (M.changeMap h a)^2), sum_mul, ← sum_sub_distrib, ← cross]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  simp only [changeMap, LinearMap.sub_apply, Pi.sub_apply]
  ring

/-- SD3. An endpoint or predicted score attains at least half the mean
squared predictive change. The same threshold is used in every context. -/
theorem exists_threshold (h : M.B → ℝ) (hh : ∀ b, h b ∈ Set.Icc (0 : ℝ) 1) :
    ∃ t ∈ insert 0 (insert 1 (M.knots h)), t ∈ Set.Icc (0 : ℝ) 1 ∧
      M.energy h / 2 ≤ M.value (M.task h t) := by
  obtain ⟨A, ha, he⟩ := quadrature (M.knots h) 0 1 zero_le_one
  obtain ⟨t, ht, ht', hv⟩ := ha (fun t => M.value (M.task h t))
  rw [M.threshold_average h hh A (fun x hx => he x (.inl hx)), sub_zero, one_mul] at hv
  exact ⟨t, ht, ht', hv⟩

end STE.Operational.SharedDecision.Model
