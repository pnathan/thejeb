import Ste.Operational.Literature.R43.ActionCost

/-! Local minimization of conditional entropy on disjoint observed cells. -/
noncomputable section
namespace STE.Operational.Extensions
open Shannon Shannon.Law Finset
open scoped Classical
variable {W A : Type*} [Fintype W] (μ : Law W) (P : Setoid W)

/-- Contribution of a realized cell to conditional entropy, including
its probability. The local comparison only uses actions within the cell. -/
def contribution (f : W → A) (q : Quotient P) :=
  ∑ x ∈ univ.filter (fun x => Quotient.mk P x = q),
    -(μ.w x * Real.log (μ.mass (P ⊓ Setoid.ker f) x / μ.mass P x))

theorem sum_contributions (f : W → A) :
    ∑ q, contribution μ P f q = μ.cond P (Setoid.ker f) := by
  unfold contribution Law.cond
  rw [sum_fiberwise, sum_neg_distrib]

theorem contribution_local (f g : W → A) (q : Quotient P)
    (h : ∀ x, Quotient.mk P x = q → f x = g x) :
    contribution μ P f q = contribution μ P g q := by
  refine sum_congr rfl fun x hx => ?_
  have ex := (mem_filter.mp hx).2
  have hb : block (P ⊓ Setoid.ker f) x = block (P ⊓ Setoid.ker g) x := by
    ext y
    rw [mem_block, mem_block]
    change P.r x y ∧ f x = f y ↔ P.r x y ∧ g x = g y
    by_cases e : P.r x y
    · rw [h x ex, h y ((Quotient.sound e).symm.trans ex)]
    · simp [e]
  unfold mass
  rw [hb]

variable (R : W → A → Prop)

/-- A feasible policy minimizes the global conditional entropy exactly
when no admissible change on one fiber lowers that fiber's contribution.
The competitor g need only be valid on that fiber. -/
theorem local_optimum (f : W → A) (hf : ∀ x, R x (f x)) :
    (∀ g : W → A, (∀ x, R x (g x)) →
      μ.cond P (Setoid.ker f) ≤ μ.cond P (Setoid.ker g)) ↔
    ∀ (q : Quotient P) (g : W → A), (∀ x, Quotient.mk P x = q → R x (g x)) →
      contribution μ P f q ≤ contribution μ P g q := by
  simp_rw [← sum_contributions]
  constructor
  · intro opt q g hg
    let k := fun x => if Quotient.mk P x = q then g x else f x
    have hk (x : W) : R x (k x) := by
      unfold k
      split
      · exact hg x ‹_›
      · exact hf x
    have eq := contribution_local μ P k g q (fun x hx => by simp [k, hx])
    by_contra! hlt
    apply (opt k hk).not_gt
    apply sum_lt_sum
    · intro r _
      by_cases he : r = q
      · subst r
        exact eq.trans_le hlt.le
      · exact le_of_eq (contribution_local μ P k f r (fun x hx => by simp [k, hx, he]))
    · exact ⟨q, mem_univ q, eq.trans_lt hlt⟩
  · intro localMin g hg
    exact sum_le_sum fun q _ => localMin q g (fun x _ => hg x)

end STE.Operational.Extensions
