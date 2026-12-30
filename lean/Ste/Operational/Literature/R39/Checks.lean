import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Ste.Operational.Policies
import Ste.Operational.Literature.R21.FiniteLaw
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Two independent checks prompted by Lazarev, arXiv:2608.13917v1.
They test the deterministic equality condition and a strict-curvature inference.
They do not assume the paper's classification. -/
noncomputable section
namespace STE.Operational.R39

open R21
/-! Bringing a required statistic into the STE action test.
For positive laws, the statistic can be their likelihood ratio. -/
section Budget

variable {X A B C : Type*}

/-- A sufficient reading retaining the statistic can be coarsened to the
statistic paired with one valid action, even for a multivalued task. -/
theorem joint_policy (R : X → A → Prop) (s : X → B) (T : Setoid X) :
    T ≤ Setoid.ker s ∧ Sufficient R T ↔
      ∃ f : X → A, (∀ w, R w (f w)) ∧ T ≤ Setoid.ker (fun w => (s w, f w)) := by
  rw [sufficient_iff_policy]
  constructor
  · rintro ⟨hs, f, hf, ht⟩
    exact ⟨f, hf, fun _ _ h => Prod.ext (hs h) (ht h)⟩
  · rintro ⟨f, hf, h⟩
    exact ⟨fun _ _ e => congrArg Prod.fst (h e), f, hf, fun _ _ e => congrArg Prod.snd (h e)⟩

/-- Feasibility at every budget can be tested just on valid policies.
The order on setoids puts finer partitions lower. -/
theorem joint_budget [Preorder C] (R : X → A → Prop) (s : X → B)
    (cost : Setoid X → C) (hc : Antitone cost) (b : C) :
    (∃ T : Setoid X, T ≤ Setoid.ker s ∧ Sufficient R T ∧ cost T ≤ b) ↔
      ∃ f : X → A, (∀ w, R w (f w)) ∧ cost (Setoid.ker (fun w => (s w, f w))) ≤ b := by
  constructor
  · rintro ⟨T, hs, ht, hb⟩
    obtain ⟨f, hf, he⟩ := (joint_policy R s T).mp ⟨hs, ht⟩
    exact ⟨f, hf, (hc he).trans hb⟩
  · rintro ⟨f, hf, hb⟩
    let T := Setoid.ker (fun w => (s w, f w))
    obtain ⟨hs, ht⟩ := (joint_policy R s T).mpr ⟨f, hf, le_rfl⟩
    exact ⟨T, hs, ht, hb⟩

end Budget


/-- A fair second bit is ancillary for distinguishing these two laws. -/
def biased : Law (Bool × Bool) where
  w z := if z.1 then 3/8 else 1/8
  nonneg z := by split <;> norm_num
  total := by norm_num [Fintype.sum_prod_type]

def uniform : Law (Bool × Bool) where
  w _ := 1/4
  nonneg _ := by norm_num
  total := by norm_num [Fintype.sum_prod_type]

def divergence {X : Type*} [Fintype X] (F : ℝ → ℝ) (p q : Law X) : ℝ :=
  ∑ x, q.w x * F (p.w x / q.w x)

theorem ratio_retained (z : Bool × Bool) :
    biased.w z / uniform.w z =
      (biased.push Prod.fst).w z.1 / (uniform.push Prod.fst).w z.1 := by
  rcases z with ⟨_|_, b⟩ <;> norm_num [Law.push, biased, uniform, Fintype.sum_prod_type]

theorem all_divergences_retained (F : ℝ → ℝ) :
    divergence F biased uniform =
      divergence F (biased.push Prod.fst) (uniform.push Prod.fst) := by
  norm_num [divergence, Law.push, biased, uniform, Fintype.sum_prod_type]
  ring

/-- The same observation solves the first task and fails the second. -/
theorem outcomes_differ :
    Sufficient (fun z : Bool × Bool => fun a => a = z.1) (Setoid.ker Prod.fst) ∧
    ¬ Sufficient (fun z : Bool × Bool => fun a => a = z.2) (Setoid.ker Prod.fst) := by
  constructor
  · intro z
    exact face_iff.mpr ⟨z.1, fun _ h => h⟩
  · intro h
    obtain ⟨a,ha⟩ := face_iff.mp (h (false,false))
    exact Bool.false_ne_true ((ha (false,false) rfl).symm.trans (ha (false,true) rfl))

/-- Retaining the second bit solves its task but loses the likelihood ratio. -/
theorem second_bit :
    Sufficient (fun z : Bool × Bool => fun a => a = z.2) (Setoid.ker Prod.snd) ∧
    ¬ ∃ f : Bool → ℝ, ∀ z : Bool × Bool, biased.w z / uniform.w z = f z.2 := by
  constructor
  · intro z
    exact face_iff.mpr ⟨z.2, fun _ h => h⟩
  · rintro ⟨f,h⟩
    have ht := h (true,false)
    have hf := h (false,false)
    norm_num [biased, uniform] at ht hf
    linarith

/-- Candidate for testing the paragraph after Corollary 3.1. -/
def g (t : ℝ) := t^3 - 4*t^2 + 6*t - 4
def Fg (t : ℝ) := t * g t - g 1

theorem g_strict : StrictMono g := by
  intro x y h
  have hp : 0 < (y-x) * (((x+y)/2 - 4/3)^2 * 3 + (x-y)^2 / 4 + 2/3) := by
    have : 0 < y-x := sub_pos.mpr h
    positivity
  unfold g
  linarith only [hp]

theorem quartic (t : ℝ) : Fg t = (t-1)^4 := by unfold Fg g; ring

private theorem tangent (x z : ℝ) (hne : x ≠ z) :
    (z-1)^4 + 4*(z-1)^3*(x-z) < Fg x := by
  rw [quartic]
  have q : 0 < (x+z-2)^2 + 2*(z-1)^2 := by
    by_cases h : z = 1
    · subst z
      simpa [show x + 1 - 2 = x - 1 by ring] using sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by norm_num)
        (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))
  linarith only [mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) q]

theorem Fg_strict : StrictConvexOn ℝ Set.univ Fg := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ h a b ha hb hw
  simp only [smul_eq_mul]
  let z := a*x + b*y
  have hx : x ≠ z := by
    intro e
    apply h
    apply mul_left_cancel₀ hb.ne'
    unfold z at e
    linear_combination e + x * hw
  have hy : y ≠ z := by
    intro e
    apply h
    apply mul_left_cancel₀ ha.ne'
    unfold z at e
    linear_combination -e - y * hw
  change Fg z < _
  rw [quartic z]
  have hl := add_lt_add (mul_lt_mul_of_pos_left (tangent x z hx) ha)
    (mul_lt_mul_of_pos_left (tangent y z hy) hb)
  refine lt_of_eq_of_lt ?_ hl
  have hz : a*x+b*y = z := rfl
  linear_combination (4*(z-1)^3*z - (z-1)^4) * hw - 4*(z-1)^3 * hz

theorem reciprocal_strict : StrictConvexOn ℝ (Set.Ioi 0) (fun t => g (1/t)) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy h a b ha hb hw
  change 0 < x at hx
  change 0 < y at hy
  simp only [smul_eq_mul]
  let z := a*x + b*y
  have hz : 0 < z := by unfold z; positivity
  have aux (u : ℝ) (hu : 0 < u) : g (1/u) = u * (Fg (1/u) + g 1) := by
    unfold Fg
    field_simp
    ring
  have arg : a*x/z * (1/x) + b*y/z * (1/y) = 1/z := by
    field_simp
    linarith
  have v := Fg_strict.2 (Set.mem_univ (1/x)) (Set.mem_univ (1/y))
    (by simpa using h) (show 0 < a*x/z by positivity) (show 0 < b*y/z by positivity)
    (by rw [← add_div]; exact div_self hz.ne')
  simp only [smul_eq_mul, arg] at v
  have vv := (lt_div_iff₀ hz).mp (show Fg (1/z) < (a*x*Fg (1/x)+b*y*Fg (1/y))/z by
    rw [add_div, mul_div_right_comm, mul_div_right_comm (b*y)]
    exact v)
  rw [aux z hz, aux x hx, aux y hy]
  unfold z at *
  linarith only [vv]

theorem g_continuous : Continuous g := by
  unfold g
  fun_prop

theorem Fg_smooth : ContDiff ℝ 2 Fg := by
  rw [show Fg = fun x => (x-1)^4 from funext quartic]
  fun_prop

theorem Fg_deriv : deriv Fg = fun t => 4*(t-1)^3 := by
  funext t
  rw [show Fg = fun x => (x-1)^4 from funext quartic]
  rw [((((hasDerivAt_id' t).sub_const (1 : ℝ)).fun_pow 4).deriv)]
  norm_num

theorem Fg_second (x : ℝ) : deriv (deriv Fg) x = 12*(x-1)^2 := by
  rw [Fg_deriv]
  rw [((((hasDerivAt_id' x).sub_const (1 : ℝ)).fun_pow 3).const_mul (4 : ℝ)).deriv]
  norm_num
  ring

theorem flat_at_one : deriv (deriv Fg) 1 = 0 := by
  norm_num [Fg_second]

end STE.Operational.R39
