import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Vigneaux v4 Theorem 4.5.4, equations (60)–(61), specialized to α = 1.
A profile `u t` means `f₁(t,1-t)` on the binary simplex; `v` is the
corresponding profile for `f₂`. All hypotheses refer only to `[0,1]`.
Equation (60) requires both positive coordinates x,y and x+y≤1; it
includes the boundary x+y=1. Equation (61) below extends to x=0 or y=0
using the separately stated endpoint values. No symmetry or measurability
is assumed or derived here.
-/
namespace STE.Operational.R21.Binary

def Endpoints (u : ℝ → ℝ) : Prop := u 0 = 0 ∧ u 1 = 0

def Eq60 (u v : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y → x + y ≤ 1 →
    (1 - y) * u ((1 - x - y) / (1 - y)) - u (1 - x) =
      (1 - x) * v ((1 - x - y) / (1 - x)) - v (1 - y)

def Eq61Interior (u : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y → x + y ≤ 1 →
    u (1 - x) + (1 - x) * u (y / (1 - x)) =
      u y + (1 - y) * u ((1 - x - y) / (1 - y))

def Eq61 (u : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x < 1 → y < 1 → x + y ≤ 1 →
    u (1 - x) + (1 - x) * u (y / (1 - x)) =
      u y + (1 - y) * u ((1 - x - y) / (1 - y))

/-- The ratios in (60) and (61) are genuine binary-simplex coordinates. -/
theorem coordinate_bounds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx1 : x < 1) (hy1 : y < 1) (hxy : x + y ≤ 1) :
    0 ≤ (1 - x - y) / (1 - y) ∧ (1 - x - y) / (1 - y) ≤ 1 ∧
    0 ≤ (1 - x - y) / (1 - x) ∧ (1 - x - y) / (1 - x) ≤ 1 ∧
    0 ≤ y / (1 - x) ∧ y / (1 - x) ≤ 1 := by
  have dx : 0 < 1 - x := by linarith
  have dy : 0 < 1 - y := by linarith
  refine ⟨div_nonneg (by linarith) dy.le, (div_le_one dy).mpr (by linarith),
    div_nonneg (by linarith) dx.le, (div_le_one dx).mpr (by linarith),
    div_nonneg hy dx.le, (div_le_one dx).mpr (by linarith)⟩

/-- The p₀=0 edge forces the second profile to be the reversed first
profile on the open interval. This is not a symmetry of the first profile. -/
theorem binary_swap_open {u v : ℝ → ℝ} (hu : Endpoints u) (hv : Endpoints v)
    (h : Eq60 u v) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    v t = u (1 - t) := by
  have ht := h t (1 - t) ht0 (by linarith) (by linarith)
  have e0 : 1 - t - (1 - t) = 0 := by ring
  rw [e0] at ht
  simp only [zero_div, hu.1, hv.1, mul_zero] at ht
  have e1 : 1 - (1 - t) = t := by ring
  rw [e1] at ht
  linarith

/-- Endpoint vanishing extends the reflected relation to the closed simplex. -/
theorem binary_swap {u v : ℝ → ℝ} (hu : Endpoints u) (hv : Endpoints v)
    (h : Eq60 u v) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    v t = u (1 - t) := by
  by_cases h0 : t = 0
  · subst t
    simpa using hv.1.trans hu.2.symm
  by_cases h1 : t = 1
  · subst t
    simpa using hv.2.trans hu.1.symm
  exact binary_swap_open hu hv h (lt_of_le_of_ne ht0 (Ne.symm h0))
    (lt_of_le_of_ne ht1 h1)

/-- Equation (60) yields equation (61) for its original positive domain. -/
theorem binary_reduce_interior {u v : ℝ → ℝ} (hu : Endpoints u) (hv : Endpoints v)
    (h : Eq60 u v) : Eq61Interior u := by
  intro x y hx hy hxy
  have hx1 : x < 1 := by linarith
  have hy1 : y < 1 := by linarith
  have dx : 0 < 1 - x := by linarith
  have hb := coordinate_bounds hx.le hy.le hx1 hy1 hxy
  have hs := binary_swap hu hv h hb.2.2.1 hb.2.2.2.1
  have ht := binary_swap hu hv h (show 0 ≤ 1 - y by linarith) (show 1 - y ≤ 1 by linarith)
  have he : 1 - (1 - x - y) / (1 - x) = y / (1 - x) := by
    field_simp
    ring
  have he' : 1 - (1 - y) = y := by ring
  rw [he] at hs
  rw [he'] at ht
  have hh := h x y hx hy hxy
  rw [hs, ht] at hh
  linarith

/-- Equation (61) also holds on both zero-coordinate boundaries, using
u(0)=u(1)=0. The points x=1 or y=1 remain outside its denominator domain. -/
theorem binary_reduce {u v : ℝ → ℝ} (hu : Endpoints u) (hv : Endpoints v)
    (h : Eq60 u v) : Eq61 u := by
  intro x y hx hy hx1 hy1 hxy
  by_cases h0 : x = 0
  · subst x
    have hn : 1 - y ≠ 0 := by linarith
    simp [hu.2, hn]
  by_cases h1 : y = 0
  · subst y
    simp [hu.1]
  exact binary_reduce_interior hu hv h x y (lt_of_le_of_ne hx (Ne.symm h0))
    (lt_of_le_of_ne hy (Ne.symm h1)) hxy

end STE.Operational.R21.Binary
