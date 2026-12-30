import Ste.Operational.Literature.R21.Adapted

/-!
# The pointwise conditioning action

Vigneaux v4, §4.2, Propositions 4.2.1 and 4.2.2 at α = 1.
Only positive events enter the averages. For a partial product, injectivity
of its outcome map into the pair of outcome types identifies the occupied
pair cells with the actual joint outcome fibers.
-/

noncomputable section

namespace STE.Operational.R21

open Finset

namespace Law

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]

private theorem pair_mass_le_left (p : Law X) (f : X → Y) (g : X → Z) (y : Y) (z : Z) :
    (p.push (fun x => (f x, g x))).w (y, z) ≤ (p.push f).w y := by
  apply sum_le_sum
  intro x _
  by_cases hf : f x = y <;> by_cases hg : g x = z <;> simp [Prod.mk.injEq, hf, hg, p.nonneg]

/-- The probability of a positive first event times a conditional probability
is the joint probability of the two events. -/
theorem successive_mass (p : Law X) (f : X → Y) (g : X → Z) (y : Y) (z : Z)
    (hy : 0 < (p.push f).w y) :
    (p.push f).w y * ((p.given f y hy).push g).w z = (p.push (fun x => (f x, g x))).w (y, z) := by
  change (p.push f).w y *
    (∑ x, if g x = z then (if f x = y then p.w x else 0) / (p.push f).w y else 0) =
    ∑ x, if (f x, g x) = (y, z) then p.w x else 0
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hf : f x = y <;> by_cases hg : g x = z <;>
    simp [Prod.mk.injEq, hf, hg]
  field_simp

theorem given_given (p : Law X) (f : X → Y) (g : X → Z) (y : Y) (z : Z)
    (hy : 0 < (p.push f).w y) (hz : 0 < ((p.given f y hy).push g).w z) :
    (p.given f y hy).given g z hz =
      p.given (fun x => (f x, g x)) (y, z)
        (p.successive_mass f g y z hy ▸ mul_pos hy hz) := by
  apply ext_weights
  intro x
  change (if g x = z then (if f x = y then p.w x else 0) / (p.push f).w y else 0) /
      ((p.given f y hy).push g).w z =
    (if (f x, g x) = (y, z) then p.w x else 0) / (p.push (fun x => (f x, g x))).w (y, z)
  rw [← p.successive_mass f g y z hy]
  by_cases hf : f x = y <;> by_cases hg : g x = z <;>
    simp [Prod.mk.injEq, hf, hg, div_div]

/-- Successive actions are the action of the joint reading. -/
theorem act_mul (p : Law X) (f : X → Y) (g : X → Z) (k : Law X → ℝ) :
    act f (act g k) p = act (fun x => (f x, g x)) k p := by
  unfold act
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  by_cases hy : 0 < (p.push f).w y
  · rw [dif_pos hy, mul_sum]
    apply sum_congr rfl
    intro z _
    by_cases hz : 0 < ((p.given f y hy).push g).w z
    · have hj : 0 < (p.push (fun x => (f x, g x))).w (y, z) :=
        p.successive_mass f g y z hy ▸ mul_pos hy hz
      rw [dif_pos hz, dif_pos hj, ← mul_assoc, p.successive_mass f g y z hy, p.given_given f g y z hy hz]
    · have hj : ¬ 0 < (p.push (fun x => (f x, g x))).w (y, z) := by
        rw [← p.successive_mass f g y z hy]
        exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hy.le (le_of_not_gt hz))
      rw [dif_neg hz, dif_neg hj, mul_zero]
  · rw [dif_neg hy]
    symm
    apply sum_eq_zero
    intro z _
    exact dif_neg (fun hj => hy (hj.trans_le (p.pair_mass_le_left f g y z)))

/-- Pointwise pullback of functionals commutes with the conditioning action. -/
theorem act_pull (p : Law X) (f : X → Y) (g : Y → Z) (k : Law Y → ℝ) :
    act (g ∘ f) (fun q => k (q.push f)) p = act g k (p.push f) := by
  unfold act
  apply sum_congr rfl
  intro z _
  have hm := congrArg (fun q : Law Z => q.w z) (p.push_comp f g)
  by_cases h : 0 < (p.push (g ∘ f)).w z
  · have h' : 0 < ((p.push f).push g).w z := hm.symm ▸ h
    rw [dif_pos h, dif_pos h']
    dsimp only
    rw [p.condition_push f g z h]
    exact congrArg (fun a => a * k ((p.push f).given g z h')) hm.symm
  · have h' : ¬ 0 < ((p.push f).push g).w z := hm.symm ▸ h
    rw [dif_neg h, dif_neg h']

/-- Injective relabeling of a reading leaves its action unchanged. -/
theorem act_post_injective (p : Law X) (f : X → Y) (g : Y → Z)
    (hg : Function.Injective g) (k : Law X → ℝ) :
    act (g ∘ f) k p = act f k p := by
  let e : Y ↪ Z := ⟨g, hg⟩
  have hm (y : Y) : (p.push (g ∘ f)).w (g y) = (p.push f).w y := by
    simp only [push, Function.comp_apply]
    apply sum_congr rfl
    intro x _
    by_cases hx : f x = y
    · rw [if_pos hx, if_pos (congrArg g hx)]
    · rw [if_neg hx, if_neg (fun h => hx (hg h))]
  let term (z : Z) := if h : 0 < (p.push (g ∘ f)).w z then
    (p.push (g ∘ f)).w z * k (p.given (g ∘ f) z h) else 0
  change ∑ z, term z = act f k p
  calc
    _ = ∑ z ∈ univ.map e, term z := by
      symm
      apply sum_subset (subset_univ _)
      intro z _ hz
      have hz' (x : X) : g (f x) ≠ z := fun hx =>
        hz (mem_map.mpr ⟨f x, mem_univ _, hx⟩)
      have h0 : (p.push (g ∘ f)).w z = 0 := by
        apply sum_eq_zero
        intro x _
        exact if_neg (hz' x)
      exact dif_neg (by rw [h0]; exact lt_irrefl 0)
    _ = _ := by
      rw [sum_map]
      apply sum_congr rfl
      intro y _
      change term (g y) = _
      unfold term
      by_cases hy : 0 < (p.push f).w y
      · have hy' : 0 < (p.push (g ∘ f)).w (g y) := (hm y).symm ▸ hy
        rw [dif_pos hy', dif_pos hy]
        have hgiven : p.given (g ∘ f) (g y) hy' = p.given f y hy := by
          apply ext_weights
          intro x
          change (if g (f x) = g y then p.w x else 0) / (p.push (g ∘ f)).w (g y) =
            (if f x = y then p.w x else 0) / (p.push f).w y
          rw [hm]
          by_cases hx : f x = y
          · rw [if_pos hx, if_pos (congrArg g hx)]
          · rw [if_neg hx, if_neg (fun h => hx (hg h))]
        rw [hgiven, hm]
      · have hy' : ¬ 0 < (p.push (g ∘ f)).w (g y) := (hm y).symm ▸ hy
        rw [dif_neg hy', dif_neg hy]

/-- An observation with a single possible value acts as the identity. -/
theorem act_unique [Unique Y] (p : Law X) (f : X → Y) (k : Law X → ℝ) :
    act f k p = k p := by
  unfold act
  rw [Fintype.sum_unique]
  have h : (p.push f).w default = 1 := by
    simpa using (p.push f).total
  have hp : 0 < (p.push f).w default := h.symm ▸ zero_lt_one
  rw [dif_pos hp]
  have hg : p.given f default hp = p := by
    apply ext_weights
    intro x
    change (if f x = default then p.w x else 0) / (p.push f).w default = p.w x
    rw [if_pos (Subsingleton.elim (f x) (default : Y)), h, div_one]
  rw [hg, h, one_mul]

end Law

namespace Adapted

universe u v
variable {O : Type u} [PartialOrder O] {I : FiniteStructure.{u, v} O} (Q : Adapted I)

local instance outcomeFintype (o : O) : Fintype (I.Outcome o) := by
  letI : Finite (I.Outcome o) := I.outcome_finite o
  exact Fintype.ofFinite _

local instance outcomeDecidableEq (o : O) : DecidableEq (I.Outcome o) := Classical.decEq _

/-- Marginalization restricted to an adapted family. -/
def marginal {a b : O} (h : a ≤ b) (p : ↥(Q.laws a)) : ↥(Q.laws b) :=
  ⟨p.val.push (I.project h), Q.marginal_closed h p.val p.property⟩

/-- The pointwise action of an observation on functionals on an adapted family. -/
def action {a b : O} (h : a ≤ b) (k : ↥(Q.laws a) → ℝ) (p : ↥(Q.laws a)) : ℝ :=
  ∑ y, if hy : 0 < (p.val.push (I.project h)).w y then
    (p.val.push (I.project h)).w y *
      k ⟨p.val.given (I.project h) y hy, Q.condition_closed h p.val p.property y hy⟩
  else 0

theorem action_agrees {a b : O} (h : a ≤ b) {k : ↥(Q.laws a) → ℝ}
    {l : Law (I.Outcome a) → ℝ} (hl : ∀ q : ↥(Q.laws a), l q.val = k q)
    (p : ↥(Q.laws a)) :
    Law.act (I.project h) l p.val = Q.action h k p := by
  unfold Law.act action
  apply sum_congr rfl
  intro y _
  split
  · rename_i hy
    rw [hl ⟨_, Q.condition_closed h p.val p.property y hy⟩]
  · rfl

private def extendFunctional {a : O} (k : ↥(Q.laws a) → ℝ) (p : Law (I.Outcome a)) : ℝ := by
  classical
  exact if h : p ∈ Q.laws a then k ⟨p, h⟩ else 0

private theorem extendFunctional_apply {a : O} (k : ↥(Q.laws a) → ℝ) (p : ↥(Q.laws a)) :
    Q.extendFunctional k p.val = k p := by
  rw [extendFunctional, dif_pos p.property]

/-- The terminal observation acts as the identity. -/
theorem action_terminal {a : O} (k : ↥(Q.laws a) → ℝ) (p : ↥(Q.laws a)) :
    Q.action (I.le_terminal a) k p = k p := by
  letI : Unique (I.Outcome I.terminal) := I.terminal_unique
  rw [← Q.action_agrees (I.le_terminal a) (Q.extendFunctional_apply k) p, Law.act_unique]
  exact Q.extendFunctional_apply k p

/-- Successive actions agree with the action of the actual partial product. -/
theorem action_mul {a b c m : O} (hab : a ≤ b) (hac : a ≤ c) (hm : IsProduct m b c)
    (k : ↥(Q.laws a) → ℝ) (p : ↥(Q.laws a)) :
    Q.action hab (Q.action hac k) p = Q.action (hm.2.2 a hab hac) k p := by
  let l := Q.extendFunctional k
  have hl (q : ↥(Q.laws a)) : l q.val = k q := Q.extendFunctional_apply k q
  have hact (q : ↥(Q.laws a)) : Law.act (I.project hac) l q.val = Q.action hac k q :=
    Q.action_agrees hac hl q
  rw [← Q.action_agrees hab hact p, ← Q.action_agrees (hm.2.2 a hab hac) hl p, Law.act_mul]
  let j (x : I.Outcome m) := (I.project hm.1 x, I.project hm.2.1 x)
  have he : (fun x => (I.project hab x, I.project hac x)) = j ∘ I.project (hm.2.2 a hab hac) :=
    funext fun x => Prod.ext (I.project_comp (hm.2.2 a hab hac) hm.1 x).symm
      (I.project_comp (hm.2.2 a hab hac) hm.2.1 x).symm
  rw [he, Law.act_post_injective p.val _ j (I.product_injective hm)]

/-- Pullback along an adapted marginal intertwines the actions. -/
theorem action_pull {a b c : O} (hab : a ≤ b) (hbc : b ≤ c)
    (k : ↥(Q.laws b) → ℝ) (p : ↥(Q.laws a)) :
    Q.action (hab.trans hbc) (fun q => k (Q.marginal hab q)) p =
      Q.action hbc k (Q.marginal hab p) := by
  let l := Q.extendFunctional k
  have hl (q : ↥(Q.laws b)) : l q.val = k q := Q.extendFunctional_apply k q
  have hleft (q : ↥(Q.laws a)) :
      l (q.val.push (I.project hab)) = k (Q.marginal hab q) :=
    hl (Q.marginal hab q)
  rw [← Q.action_agrees (hab.trans hbc) (l := fun r => l (r.push (I.project hab))) hleft p,
    ← Q.action_agrees hbc hl (Q.marginal hab p)]
  rw [← show I.project hbc ∘ I.project hab = I.project (hab.trans hbc)
    from funext (I.project_comp hab hbc), Law.act_pull]
  rfl

end Adapted

end STE.Operational.R21
