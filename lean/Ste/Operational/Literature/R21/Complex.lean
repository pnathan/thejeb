import Ste.Operational.Literature.R21.Measurable

/-!
# Low-degree measurable information cochains at alpha = 1

The families below are the generator coordinates of Vigneaux's natural
cochains in degrees zero, one, and two. `locality` is naturality under
pullback of a probability law along an information projection. The degree-one
coboundary is the action-minus-identity map; the next coboundary is the
bar differential `Y.f[Z] - f[YZ] + f[Y]`.
-/

noncomputable section

namespace STE.Operational.R21

open scoped Classical

universe u v
variable {O : Type u} [PartialOrder O] {I : FiniteStructure.{u,v} O}

local instance cochainOutcomeFintype (I : FiniteStructure.{u,v} O) (o : O) : Fintype (I.Outcome o) := by
  letI : Finite (I.Outcome o) := I.outcome_finite o
  exact Fintype.ofFinite _

local instance cochainOutcomeDecidableEq (I : FiniteStructure.{u,v} O) (o : O) : DecidableEq (I.Outcome o) :=
  Classical.decEq _

namespace Adapted

/-- A measurable natural zero-cochain on the adapted law family. -/
@[ext]
structure Cochain0 (Q : Adapted I) where
  eval : (a : O) → ↥(Q.laws a) → ℝ
  measurable_eval : ∀ a, Measurable (eval a)
  locality : ∀ {a b} (h : a ≤ b) (p : ↥(Q.laws a)),
    eval b (Q.marginal h p) = eval a p

/-- A measurable natural one-cochain, indexed by one observable above its carrier. -/
@[ext]
structure Cochain1 (Q : Adapted I) where
  eval : ∀ {a b}, a ≤ b → ↥(Q.laws a) → ℝ
  measurable_eval : ∀ {a b} (h : a ≤ b), Measurable (eval h)
  locality : ∀ {d a b} (hda : d ≤ a) (hab : a ≤ b) (p : ↥(Q.laws d)),
    eval (le_trans hda hab) p = eval hab (Q.marginal hda p)

/-- A measurable natural two-cochain, indexed by a compatible pair of readings.
The product witness is explicit because products in a finite information
structure are required only for pairs with a common refinement. -/
@[ext]
structure Cochain2 (Q : Adapted I) where
  eval : ∀ {a b c m} (_hab : a ≤ b) (_hac : a ≤ c), IsProduct m b c →
    ↥(Q.laws a) → ℝ
  measurable_eval : ∀ {a b c m} (hab : a ≤ b) (hac : a ≤ c) (hm : IsProduct m b c),
    Measurable (eval hab hac hm)
  locality : ∀ {d a b c m} (hda : d ≤ a) (hab : a ≤ b) (hac : a ≤ c)
      (hm : IsProduct m b c) (p : ↥(Q.laws d)),
    eval (le_trans hda hab) (le_trans hda hac) hm p =
      eval hab hac hm (Q.marginal hda p)

instance (Q : Adapted I) : Zero (Cochain1 Q) where
  zero := {
    eval := fun _ _ => 0
    measurable_eval := by intro a b h; exact measurable_const
    locality := by intro d a b hda hab p; rfl
  }

instance (Q : Adapted I) : Zero (Cochain2 Q) where
  zero := {
    eval := fun _ _ _ _ => 0
    measurable_eval := by intro a b c m hab hac hm; exact measurable_const
    locality := by intro d a b c m hda hab hac hm p; rfl
  }

private theorem terminal_law_unique (I : FiniteStructure.{u,v} O)
    (p q : Law (I.Outcome I.terminal)) : p = q := by
  letI : Finite (I.Outcome I.terminal) := I.outcome_finite I.terminal
  letI : Fintype (I.Outcome I.terminal) := Fintype.ofFinite _
  letI : DecidableEq (I.Outcome I.terminal) := Classical.decEq _
  letI : Unique (I.Outcome I.terminal) := I.terminal_unique
  apply Law.ext_weights
  intro x
  have hx : x = default := Subsingleton.elim _ _
  subst x
  have hp : p.w default = 1 := by simpa using p.total
  have hq : q.w default = 1 := by simpa using q.total
  rw [hp, hq]

/-- A natural zero-cochain is constant on each law space, with the same
constant across all objects. Terminality identifies every law's terminal
marginal. -/
theorem cochain0_constant (Q : Adapted I) (f : Cochain0 Q) {a : O}
    (p q : ↥(Q.laws a)) : f.eval a p = f.eval a q := by
  let h := I.le_terminal a
  have hterminal : Q.marginal h p = Q.marginal h q := by
    apply Subtype.ext
    exact terminal_law_unique I _ _
  calc
    f.eval a p = f.eval I.terminal (Q.marginal h p) := (f.locality h p).symm
    _ = f.eval I.terminal (Q.marginal h q) := congrArg (f.eval I.terminal) hterminal
    _ = f.eval a q := f.locality h q

/-- Averaging a constant functional preserves its value at alpha = 1. -/
theorem action_const (Q : Adapted I) {a b : O} (h : a ≤ b)
    (p : ↥(Q.laws a)) (c : ℝ) :
    Q.action h (fun _ => c) p = c := by
  classical
  let w := fun y : I.Outcome b => (p.val.push (I.project h)).w y
  calc
    Q.action h (fun _ => c) p = (∑ y, w y) * c := by
      change (∑ y, if hy : 0 < w y then w y * c else 0) = _
      calc
        _ = ∑ y, w y * c := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases hy : 0 < w y
          · simp [hy]
          · have hz : w y = 0 := le_antisymm (le_of_not_gt hy)
              ((p.val.push (I.project h)).nonneg y)
            simp [hz]
        _ = _ := by rw [Finset.sum_mul]
    _ = 1 * c := by rw [(p.val.push (I.project h)).total]
    _ = c := one_mul c

/-- The degree-zero coboundary `delta f[Y] = Y.f - f`. -/
def coboundary0 (Q : Adapted I) (f : Cochain0 Q) : Cochain1 Q where
  eval := fun {a b} h p => Q.action h (f.eval a) p - f.eval a p
  measurable_eval := by
    intro a b h
    exact (Q.action_measurable h (f.eval a) (f.measurable_eval a)).sub (f.measurable_eval a)
  locality := by
    intro d a b hda hab p
    calc
      _ = Q.action (le_trans hda hab)
            (fun q => f.eval a (Q.marginal hda q)) p -
            f.eval a (Q.marginal hda p) := by
          congr 1
          · exact congrArg (fun k => Q.action (le_trans hda hab) k p)
              (funext fun q => (f.locality hda q).symm)
          · exact (f.locality hda p).symm
      _ = _ := by rw [Q.action_pull hda hab (f.eval a) p]

private theorem product_le {m b c : O} (hm : IsProduct m b c) (z : O)
    (hzb : z ≤ b) (hzc : z ≤ c) : z ≤ m := by
  change m ≤ b ∧ m ≤ c ∧ ∀ z, z ≤ b → z ≤ c → z ≤ m at hm
  exact hm.2.2 z hzb hzc

/-- The degree-one coboundary `delta f[Y,Z] = Y.f[Z] - f[YZ] + f[Y]`. -/
def coboundary1 (Q : Adapted I) (f : Cochain1 Q) : Cochain2 Q where
  eval := fun {a b c m} hab hac hm p =>
    Q.action hab (f.eval hac) p - f.eval (product_le hm a hab hac) p + f.eval hab p
  measurable_eval := by
    intro a b c m hab hac hm
    exact ((Q.action_measurable hab (f.eval hac) (f.measurable_eval hac)).sub
      (f.measurable_eval (product_le hm a hab hac))).add (f.measurable_eval hab)
  locality := by
    intro d a b c m hda hab hac hm p
    have hJoinA : a ≤ m := product_le hm a hab hac
    have hJoinD : d ≤ m := product_le hm d (le_trans hda hab) (le_trans hda hac)
    have hj : hJoinD = le_trans hda hJoinA := Subsingleton.elim _ _
    change Q.action (le_trans hda hab) (f.eval (le_trans hda hac)) p -
        f.eval hJoinD p +
        f.eval (le_trans hda hab) p =
      Q.action hab (f.eval hac) (Q.marginal hda p) -
        f.eval hJoinA (Q.marginal hda p) +
        f.eval hab (Q.marginal hda p)
    have hfun : (fun q => f.eval hac (Q.marginal hda q)) = f.eval (le_trans hda hac) :=
      funext fun q => (f.locality hda hac q).symm
    have hact := Q.action_pull hda hab (f.eval hac) p
    rw [hfun] at hact
    calc
      _ = Q.action hab (f.eval hac) (Q.marginal hda p) -
            f.eval hJoinA (Q.marginal hda p) + f.eval hab (Q.marginal hda p) := by
          rw [hact, hj, f.locality hda hJoinA p, f.locality hda hab p]
      _ = _ := rfl

private theorem action_sub (Q : Adapted I) {a b : O} (h : a ≤ b)
    (f g : ↥(Q.laws a) → ℝ) (p : ↥(Q.laws a)) :
    Q.action h (fun q => f q - g q) p = Q.action h f p - Q.action h g p := by
  classical
  unfold action
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : 0 < (p.val.push (I.project h)).w y
  · simp only [dif_pos hy]
    rw [mul_sub]
  · simp [dif_neg hy]

/-- Pointwise zero predicate for degree-one cochains. -/
def IsZeroCochain1 (Q : Adapted I) (f : Cochain1 Q) : Prop :=
  ∀ {a b} (h : a ≤ b) (p : ↥(Q.laws a)), f.eval h p = 0

/-- Pointwise zero predicate for degree-two cochains. -/
def IsZeroCochain2 (Q : Adapted I) (f : Cochain2 Q) : Prop :=
  ∀ {a b c m} (hab : a ≤ b) (hac : a ≤ c) (hm : IsProduct m b c)
    (p : ↥(Q.laws a)), f.eval hab hac hm p = 0

/-- The two low bar differentials compose to zero. -/
theorem coboundary1_coboundary0 (Q : Adapted I) (f : Cochain0 Q) :
    IsZeroCochain2 Q (Q.coboundary1 (Q.coboundary0 f)) := by
  intro a b c m hab hac hm p
  let hAm : a ≤ m := product_le hm a hab hac
  change Q.action hab (fun q =>
        Q.action hac (f.eval a) q - f.eval a q) p -
      (Q.action hAm (f.eval a) p - f.eval a p) +
      (Q.action hab (f.eval a) p - f.eval a p) = 0
  rw [action_sub]
  have hmul := Q.action_mul hab hac hm (f.eval a) p
  rw [hmul]
  ring

/-- Every degree-one coboundary vanishes at alpha = 1. -/
theorem coboundary0_eq_zero (Q : Adapted I) (f : Cochain0 Q) :
    IsZeroCochain1 Q (Q.coboundary0 f) := by
  intro a b hab p
  change Q.action hab (f.eval a) p - f.eval a p = 0
  let c := f.eval a p
  have hconst : f.eval a = fun _ => c := by
    funext q
    exact Q.cochain0_constant f q p
  rw [hconst]
  change Q.action hab (fun _ => c) p - c = 0
  rw [Q.action_const hab p c]
  ring

end Adapted

end STE.Operational.R21
