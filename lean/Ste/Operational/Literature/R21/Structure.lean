import Ste.InfoTopology

/-!
Finite-outcome instance of Vigneaux v4 Definition 1.2.1.  Objects need not be
finite in number. Arrows follow the partial order (finer to coarser). A meet
is required only when the two objects have a common lower bound. Since each
outcome type is finite and every singleton is measurable, its sigma algebra
is discrete; consequently maps are measurable automatically.
-/
namespace STE.Operational.R21

universe u v

/-- A categorical product in a poset, stated without choosing products globally. -/
def IsProduct {O : Type u} [PartialOrder O] (m a b : O) : Prop :=
  m ≤ a ∧ m ≤ b ∧ ∀ z, z ≤ a → z ≤ b → z ≤ m

/-- The finite-outcome, discrete version of Definition 1.2.1. -/
structure FiniteStructure (O : Type u) [PartialOrder O] where
  terminal : O
  le_terminal : ∀ o, o ≤ terminal
  product_exists : ∀ a b : O, (∃ z, z ≤ a ∧ z ≤ b) → ∃ m, IsProduct m a b
  Outcome : O → Type v
  outcome_finite : ∀ o, Finite (Outcome o)
  terminal_unique : Unique (Outcome terminal)
  project : ∀ {a b}, a ≤ b → Outcome a → Outcome b
  project_surjective : ∀ {a b} (h : a ≤ b), Function.Surjective (project h)
  project_id : ∀ (a) (x : Outcome a), project (le_refl a) x = x
  project_comp : ∀ {a b c} (hab : a ≤ b) (hbc : b ≤ c) (x : Outcome a),
    project hbc (project hab x) = project (le_trans hab hbc) x
  product_injective : ∀ {m a b} (h : IsProduct m a b),
    Function.Injective (fun x : Outcome m => (project h.1 x, project h.2.1 x))

/-- Every pair with a product has a common refinement; products remain partial. -/
theorem product_iff_common_lower {O : Type u} [PartialOrder O] (I : FiniteStructure O) (a b : O) :
    (∃ m, IsProduct m a b) ↔ ∃ z, z ≤ a ∧ z ≤ b :=
  ⟨fun ⟨m,h⟩ => ⟨m,h.1,h.2.1⟩, I.product_exists a b⟩

/-- Shannon partitions of a nonempty finite world set give an information structure.
Their products happen to be total, unlike in a general finite structure. -/
noncomputable def shannonStructure (X : Type u) [Fintype X] [Nonempty X] :
    FiniteStructure (Setoid X) where
  terminal := ⊤
  le_terminal := fun _ => le_top
  product_exists := fun a b _ => ⟨a ⊓ b, inf_le_left, inf_le_right, fun _ => le_inf⟩
  Outcome := Quotient
  outcome_finite := fun _ => inferInstance
  terminal_unique := {
    default := Quotient.mk ⊤ (Classical.arbitrary X)
    uniq := by
      intro q
      induction q using Quotient.ind with | _ x =>
      apply Quotient.sound
      trivial }
  project := fun h => Setoid.map_of_le h
  project_surjective := by
    intro a b h q
    induction q using Quotient.ind with | _ x =>
    exact ⟨Quotient.mk a x, rfl⟩
  project_id := by
    intro a q
    induction q using Quotient.ind with | _ x => rfl
  project_comp := by
    intro a b c hab hbc q
    induction q using Quotient.ind with | _ x => rfl
  product_injective := by
    intro m a b h q r he
    induction q using Quotient.ind with | _ x =>
    induction r using Quotient.ind with | _ y =>
    apply Quotient.sound
    have ha : a.r x y := Quotient.exact (Prod.mk.inj he).1
    have hb : b.r x y := Quotient.exact (Prod.mk.inj he).2
    exact h.2.2 (a ⊓ b) inf_le_left inf_le_right ⟨ha,hb⟩

end STE.Operational.R21
