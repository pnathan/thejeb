import Ste.Operational.Literature.R02.Conditioning

/-!
Vigneaux, arXiv:1709.07807v4, §§4.1–4.2, α = 1. Conditioning leaves
the carrier fixed, so unlike the strictly positive R02 law we allow zeros.
This file handles the full simplex on a single finite carrier.
-/
namespace STE.Operational.R21
open Finset

structure Law (X : Type*) [Fintype X] where
  w : X → ℝ
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

namespace Law
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
noncomputable section

def push (p : Law X) (f : X → Y) : Law Y where
  w y := ∑ x, if f x = y then p.w x else 0
  nonneg y := sum_nonneg fun x _ => by split <;> simp [p.nonneg]
  total := by rw [sum_comm]; simp [p.total]

def given (p : Law X) (f : X → Y) (y : Y) (h : 0 < (push p f).w y) : Law X where
  w x := (if f x = y then p.w x else 0) / (push p f).w y
  nonneg x := div_nonneg (by split <;> simp [p.nonneg]) h.le
  total := by simp_rw [div_eq_mul_inv]; rw [← sum_mul]; exact mul_inv_cancel₀ h.ne'

theorem off_fiber (p : Law X) (f : X → Y) (y : Y) (h : 0 < (push p f).w y)
    {x : X} (hx : f x ≠ y) : (given p f y h).w x = 0 := by
  simp [given, hx]

/-- Equation 42 evaluated on a real function, before measurability restrictions. -/
def act (f : X → Y) (g : Law X → ℝ) (p : Law X) : ℝ :=
  ∑ y, if h : 0 < (push p f).w y then (push p f).w y * g (given p f y h) else 0

theorem act_const (f : X → Y) (k : ℝ) (p : Law X) :
    act f (fun _ => k) p = k := by
  unfold act
  calc
    _ = ∑ y, (push p f).w y * k := by
      refine sum_congr rfl fun y _ => ?_
      split
      · rfl
      · next h => rw [le_antisymm (le_of_not_gt h) ((push p f).nonneg y), zero_mul]
    _ = k := by rw [← sum_mul, (push p f).total, one_mul]

end
end Law
end STE.Operational.R21
