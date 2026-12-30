import Ste.Operational.Conflict

/-! Finite indexed evidence, including repeated predicates. -/
noncomputable section
namespace STE.Operational.Noise

open scoped Classical
open Finset
variable {I Ω A : Type*} [Fintype I] (E : I → Ω → Prop) {r s t : ℕ}

def failures (x : Ω) := univ.filter fun i => ¬ E i x
def cost (x : Ω) := (failures E x).card
def feasible (r : ℕ) := {x | cost E x ≤ r}

theorem deletion_forward {x : Ω} (h : x ∈ feasible E r) :
    ∃ d : Finset I, d.card ≤ r ∧ ∀ i ∉ d, E i x := by
  refine ⟨failures E x, h, fun i hi => ?_⟩
  by_contra hn
  exact hi (mem_filter.mpr ⟨mem_univ _, hn⟩)

theorem deletion_reverse {x : Ω} {d : Finset I} (hd : d.card ≤ r) (h : ∀ i ∉ d, E i x) :
    x ∈ feasible E r := by
  apply le_trans _ hd
  apply card_le_card
  intro i hi
  by_contra hn
  exact (mem_filter.mp hi).2 (h i hn)

theorem deletion_iff (x : Ω) : x ∈ feasible E r ↔
    ∃ d : Finset I, d.card ≤ r ∧ ∀ i ∉ d, E i x :=
  ⟨deletion_forward E, fun ⟨_,hd,h⟩ => deletion_reverse E hd h⟩

theorem noise_mono : Monotone (feasible E) := fun _ _ h _ hx => le_trans hx h

theorem robust_antitone (R : Ω → A → Prop) :
    Antitone (fun r => answers R (feasible E r)) :=
  fun _ _ h => answers_antitone R (noise_mono E h)

theorem window (R : Ω → A → Prop) (hrs : r ≤ s) (hst : s ≤ t)
    (hr : Operational R (feasible E r)) (ht : Operational R (feasible E t)) :
    Operational R (feasible E s) :=
  ⟨hr.1.mono (noise_mono E hrs), face_down ht.2 (noise_mono E hst)⟩

theorem action_breakdown (R : Ω → A → Prop) (a : A) :
    a ∈ answers R (feasible E r) ↔ ∀ x, ¬ R x a → r < cost E x := by
  rw [mem_answers]
  exact ⟨fun h x hn => lt_of_not_ge (fun hx => hn (h x hx)),
    fun h x hx => Classical.byContradiction (fun hn => (not_lt_of_ge hx) (h x hn))⟩

theorem query_window (q : Ω → A) (a : A) :
    (feasible E r).Nonempty ∧ answers (fun x b => q x = b) (feasible E r) = {a} ↔
    (∃ x, q x = a ∧ cost E x ≤ r) ∧ ∀ x, q x ≠ a → r < cost E x := by
  constructor
  · rintro ⟨⟨x,hx⟩,he⟩
    have ha : a ∈ answers (fun x b => q x = b) (feasible E r) := he.symm ▸ Set.mem_singleton a
    exact ⟨⟨x,mem_answers.mp ha x hx,hx⟩, (action_breakdown E _ _).mp ha⟩
  · rintro ⟨⟨x,hq,hx⟩,hr⟩
    refine ⟨⟨x,hx⟩, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
      ((action_breakdown E _ _).mpr hr))⟩
    intro b hb
    exact (mem_answers.mp hb x hx).symm.trans hq

/-- A shared fallback survives the loss of a unique reading. -/
def sample (i x : Bool) : Prop := i = true ∧ x = false

theorem example_windows :
    feasible sample 0 = ∅ ∧ feasible sample 1 = {false} ∧ feasible sample 2 = Set.univ ∧
    ¬ Face (fun x a : Bool => x = a) (feasible sample 2) ∧
    true ∈ answers (fun x a : Bool => a = true ∨ x = a) (feasible sample 2) := by
  have hf : cost sample false = 1 := by
    have h : failures sample false = {false} := by
      ext i; cases i <;> simp [failures, sample]
    simp [cost,h]
  have ht : cost sample true = 2 := by
    have h : failures sample true = univ := by ext i; simp [failures,sample]
    simp [cost,h]
  have he : feasible sample 2 = Set.univ := by ext i; cases i <;> simp [feasible,hf,ht]
  refine ⟨?_, ?_, he, ?_, mem_answers.mpr (fun _ _ => Or.inl rfl)⟩
  · ext i; cases i <;> simp [feasible,hf,ht]
  · ext i; cases i <;> simp [feasible,hf,ht]
  · rw [he, face_iff]
    rintro ⟨a,h⟩
    exact Bool.false_ne_true ((h false trivial).trans (h true trivial).symm)

end STE.Operational.Noise
