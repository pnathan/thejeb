import Ste.Basic

/-!
# Common actions and operational knowledge

The answers to a set of possible worlds are the actions valid in every world
in the set. Operational knowledge also requires the set to contain a world.
-/

namespace STE.Operational

universe u v

variable {X : Type u} {A : Type v}

/-- The actions valid in every world in `S`. -/
def answers (R : X → A → Prop) (S : Set X) : Set A :=
  STE.partialFeasibilitySet (fun x => {a | R x a}) S

/-- A set of worlds is a face when it admits a common action. -/
def Face (R : X → A → Prop) (S : Set X) : Prop :=
  (answers R S).Nonempty

theorem mem_answers {R : X → A → Prop} {S : Set X} {a : A} :
    a ∈ answers R S ↔ ∀ x ∈ S, R x a :=
  Set.mem_iInter₂

theorem face_iff {R : X → A → Prop} {S : Set X} :
    Face R S ↔ ∃ a, ∀ x ∈ S, R x a :=
  exists_congr fun _ => mem_answers

theorem answers_antitone (R : X → A → Prop) : Antitone (answers R) :=
  fun _ _ h => STE.partialFeasibilitySet_antitone (fun x => {a | R x a}) h

theorem face_down {R : X → A → Prop} {S T : Set X} (hT : Face R T) (hST : S ⊆ T) :
    Face R S := by
  obtain ⟨a, ha⟩ := hT
  exact ⟨a, answers_antitone R hST ha⟩

@[simp]
theorem answers_empty (R : X → A → Prop) : answers R ∅ = Set.univ := by
  ext a
  simp [mem_answers]

/-- An empty set of worlds admits a common action exactly when an action exists. -/
theorem face_empty_iff (R : X → A → Prop) : Face R ∅ ↔ Nonempty A := by
  rw [Face, answers_empty]
  exact ⟨fun ⟨a, _⟩ => ⟨a⟩, fun ⟨a⟩ => ⟨a, Set.mem_univ a⟩⟩

@[simp]
theorem answers_singleton (R : X → A → Prop) (x : X) :
    answers R {x} = {a | R x a} := by
  ext a
  simp [mem_answers]

theorem answers_union (R : X → A → Prop) (S T : Set X) :
    answers R (S ∪ T) = answers R S ∩ answers R T := by
  ext a
  simp only [mem_answers, Set.mem_union, Set.mem_inter_iff]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun ⟨hS, hT⟩ x hx => hx.elim (hS x) (hT x)⟩

set_option linter.dupNamespace false in
/-- A nonempty set of possible worlds admits a common action. -/
def Operational (R : X → A → Prop) (S : Set X) : Prop :=
  S.Nonempty ∧ Face R S

theorem operational_iff {R : X → A → Prop} {S : Set X} :
    Operational R S ↔ S.Nonempty ∧ ∃ a, ∀ x ∈ S, R x a :=
  and_congr_right fun _ => face_iff

theorem sound_at_world {R : X → A → Prop} {S : Set X} {x : X} {a : A}
    (hx : x ∈ S) (ha : a ∈ answers R S) : R x a :=
  mem_answers.mp ha x hx

end STE.Operational
