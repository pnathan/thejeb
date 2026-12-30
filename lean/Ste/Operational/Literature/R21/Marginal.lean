import Ste.Operational.Literature.R21.FiniteLaw

/-!
# Marginalization and positive conditioning

Vigneaux, *Information structures and their cohomology*, arXiv:1709.07807v4,
§4.1, p. 28. Equation (40) defines marginalization by fiber sums. Equation
(41) defines conditioning on a positive event, and the calculation immediately
following (41) proves that this conditioning commutes with marginalization.
Here the two arrows are composable maps of finite outcome types.
-/

namespace STE.Operational.R21.Law

open Finset

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Finite laws are determined by their outcome weights. -/
@[ext] theorem ext_weights {p q : Law X} (h : ∀ x, p.w x = q.w x) : p = q := by
  cases p
  cases q
  congr
  exact funext h

@[simp] theorem push_id [DecidableEq X] (p : Law X) : push p id = p := by
  apply ext_weights
  intro x
  change (∑ y, if y = x then p.w y else 0) = p.w x
  rw [sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

/-- Pushing along two successive arrows sums over the fibers of their composite. -/
theorem push_comp [DecidableEq Y] [DecidableEq Z] (p : Law X) (f : X → Y) (g : Y → Z) :
    push (push p f) g = push p (g ∘ f) := by
  apply ext_weights
  intro z
  simp only [push, Function.comp_apply]
  simp_rw [ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  calc
    _ = ∑ y, if f x = y then (if g (f x) = z then p.w x else 0) else 0 := by
      apply sum_congr rfl
      intro y _
      by_cases h : f x = y <;> simp [h]
    _ = _ := by simp

/-- The commutation calculation after Vigneaux's Eq. (41) on a positive fiber. -/
theorem condition_push [DecidableEq Y] [DecidableEq Z] (p : Law X) (f : X → Y) (g : Y → Z)
    (z : Z) (h : 0 < (push p (g ∘ f)).w z) :
    push (given p (g ∘ f) z h) f =
      given (push p f) g z (by rw [push_comp]; exact h) := by
  apply ext_weights
  intro y
  change (∑ x, if f x = y then
      (if g (f x) = z then p.w x else 0) / (push p (g ∘ f)).w z else 0) =
    (if g y = z then (push p f).w y else 0) / (push (push p f) g).w z
  rw [push_comp]
  calc
    _ = (∑ x, if f x = y then (if g (f x) = z then p.w x else 0) else 0) /
        (push p (g ∘ f)).w z := by
      simp only [div_eq_mul_inv, sum_mul, ite_mul, zero_mul]
    _ = _ := by
      congr 1
      change (∑ x, if f x = y then (if g (f x) = z then p.w x else 0) else 0) =
        if g y = z then (∑ x, if f x = y then p.w x else 0) else 0
      rw [ite_sum_zero]
      apply sum_congr rfl
      intro x _
      by_cases he : f x = y <;> simp [he]

end STE.Operational.R21.Law
