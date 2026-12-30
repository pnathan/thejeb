import Ste.Operational.Literature.R21.Complex

/-! # The zero values forced by idempotence (Vigneaux, Proposition 4.5.1)

All laws used below must belong to the adapted family. Arbitrary adapted
families need not contain all point masses on the ambient outcome sets.
-/

noncomputable section
namespace STE.Operational.R21.Adapted
open Finset
open scoped Classical

universe u v
variable {O : Type u} [PartialOrder O] {I : FiniteStructure.{u,v} O} (Q : Adapted I)

local instance rigidityFintype (o : O) : Fintype (I.Outcome o) := by
  letI : Finite (I.Outcome o) := I.outcome_finite o
  exact Fintype.ofFinite _

/-- At a point mass, conditioning the law on the identity leaves it unchanged. -/
theorem action_point (a : O) (p : ↥(Q.laws a)) (x : I.Outcome a)
    (hd : ∀ y, p.val.w y = if y = x then 1 else 0) (k : ↥(Q.laws a) → ℝ) :
    Q.action (le_refl a) k p = k p := by
  have hm := marginal_identity I a p.val
  have hw : (p.val.push (I.project (le_refl a))).w x = 1 := by rw [hm, hd, if_pos rfl]
  have hp : 0 < (p.val.push (I.project (le_refl a))).w x := by rw [hw]; exact zero_lt_one
  have he : (⟨p.val.given (I.project (le_refl a)) x hp,
      Q.condition_closed _ p.val p.property x hp⟩ : ↥(Q.laws a)) = p := by
    apply Subtype.ext
    apply Law.ext_weights
    intro y
    change (if I.project (le_refl a) y = x then p.val.w y else 0) /
      (p.val.push (I.project (le_refl a))).w x = p.val.w y
    rw [I.project_id, hw, div_one, hd]
    split <;> rfl
  unfold action
  rw [sum_eq_single x]
  · rw [dif_pos hp, he, hw, one_mul]
  · intro y _ hy
    have hz : ¬ 0 < (p.val.push (I.project (le_refl a))).w y := by
      rw [hm, hd, if_neg hy]
      exact lt_irrefl _
    rw [dif_neg hz]
  · simp

theorem cocycle_self (f : Q.Cochain1) (hf : Q.IsZeroCochain2 (Q.coboundary1 f))
    (a : O) (p : ↥(Q.laws a)) : Q.action (le_refl a) (f.eval (le_refl a)) p = 0 := by
  have hprod : IsProduct a a a := ⟨le_rfl, le_rfl, fun _ h _ => h⟩
  have e := hf (le_refl a) (le_refl a) hprod p
  change Q.action (le_refl a) (f.eval (le_refl a)) p - f.eval (le_refl a) p +
    f.eval (le_refl a) p = 0 at e
  simpa only [sub_add_cancel] using e

theorem cocycle_point (f : Q.Cochain1) (hf : Q.IsZeroCochain2 (Q.coboundary1 f))
    (a : O) (p : ↥(Q.laws a)) (x : I.Outcome a)
    (hd : ∀ y, p.val.w y = if y = x then 1 else 0) : f.eval (le_refl a) p = 0 :=
  (Q.action_point a p x hd _).symm.trans (Q.cocycle_self f hf a p)

theorem cocycle_singleton (f : Q.Cochain1) (hf : Q.IsZeroCochain2 (Q.coboundary1 f))
    (a : O) (p : ↥(Q.laws a)) [Subsingleton (I.Outcome a)] : f.eval (le_refl a) p = 0 := by
  obtain ⟨x, _⟩ := I.project_surjective (I.le_terminal a) I.terminal_unique.default
  apply Q.cocycle_point f hf a p x
  intro y
  rw [if_pos (Subsingleton.elim y x)]
  have e := p.val.total
  rw [sum_eq_single y] at e
  · exact e
  · exact fun z _ h => (h (Subsingleton.elim z y)).elim
  · simp

end STE.Operational.R21.Adapted
