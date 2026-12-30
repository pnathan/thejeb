import Ste.Operational.Literature.R21.Structure
import Ste.Operational.Literature.R21.Marginal

/-! Adapted finite probability subfunctors, with positive-event conditioning. -/
noncomputable section
namespace STE.Operational.R21

universe u v
variable {O : Type u} [PartialOrder O] (I : FiniteStructure.{u,v} O)

local instance outcomeFintype (o : O) : Fintype (I.Outcome o) := by
  letI : Finite (I.Outcome o) := I.outcome_finite o
  exact Fintype.ofFinite _
local instance outcomeDecidableEq (o : O) : DecidableEq (I.Outcome o) := Classical.decEq _

/-- A subfunctor of finite laws closed under conditioning on positive events. -/
structure Adapted where
  laws : ∀ o, Set (Law (I.Outcome o))
  marginal_closed : ∀ {a b} (h : a ≤ b) (p : Law (I.Outcome a)),
    p ∈ laws a → Law.push p (I.project h) ∈ laws b
  condition_closed : ∀ {a b} (h : a ≤ b) (p : Law (I.Outcome a)),
    p ∈ laws a → ∀ y (hy : 0 < (Law.push p (I.project h)).w y),
      Law.given p (I.project h) y hy ∈ laws a

/-- The full simplex is stable under all marginals and positive conditioning. -/
def fullSimplex : Adapted I where
  laws := fun _ => Set.univ
  marginal_closed := by intros; trivial
  condition_closed := by intros; trivial

theorem marginal_identity (a : O) (p : Law (I.Outcome a)) :
    Law.push p (I.project (le_refl a)) = p := by
  have hf : I.project (le_refl a) = id := funext (I.project_id a)
  rw [hf, Law.push_id]

theorem marginal_composition {a b c : O} (hab : a ≤ b) (hbc : b ≤ c)
    (p : Law (I.Outcome a)) :
    Law.push (Law.push p (I.project hab)) (I.project hbc) =
      Law.push p (I.project (le_trans hab hbc)) := by
  rw [Law.push_comp]
  congr 1
  funext x
  exact I.project_comp hab hbc x

/-- A surjective map of finite outcome sets induces a surjective simplex map. -/
theorem push_surjective {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (hf : Function.Surjective f) : Function.Surjective (fun p : Law X => Law.push p f) := by
  classical
  intro q
  let s : Y → X := Function.surjInv hf
  have hs : f ∘ s = id := funext (Function.rightInverse_surjInv hf)
  refine ⟨Law.push q s, ?_⟩
  change Law.push (Law.push q s) f = q
  rw [Law.push_comp, hs, Law.push_id]

/-- Full-simplex marginals are onto; this need not hold for an adapted subfunctor. -/
theorem full_marginal_onto {a b : O} (h : a ≤ b) :
    Function.Surjective (fun p : Law (I.Outcome a) => Law.push p (I.project h)) :=
  push_surjective (I.project h) (I.project_surjective h)

/-- Surjectivity for a general adapted family is an additional assumption. -/
def Adapted.MarginalsOnto (Q : Adapted I) : Prop :=
  ∀ {a b} (h : a ≤ b) (q : Law (I.Outcome b)), q ∈ Q.laws b →
    ∃ p : Law (I.Outcome a), p ∈ Q.laws a ∧ Law.push p (I.project h) = q

theorem full_marginals_onto : (fullSimplex I).MarginalsOnto := by
  intro a b h q _
  obtain ⟨p,hp⟩ := full_marginal_onto I h q
  exact ⟨p, trivial, hp⟩

end STE.Operational.R21
