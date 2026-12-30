import Ste.Operational.Policies
import Mathlib.Topology.Compactness.Compact

/-!
Reading experiment for Hunt, Sands and Stucki (2023), DOI 10.1145/3571740.
The ordered cone is the set formula of Definition 6. The action and
compactness statements are STE extensions. No LoCI representation theorem
or computability of a policy is assumed.
-/
namespace STE.Operational.R22

universe u v w
variable {X : Type u} {A : Type v} {D : Type w} (R : X → A → Prop)

section Order
variable [PartialOrder D] (f : X → D)

/-- Potential worlds after observing a provisional output d. -/
def cone (d : D) : Set X := {y | d ≤ f y}

theorem mutual_iff (x y : X) :
    y ∈ cone f (f x) ∧ x ∈ cone f (f y) ↔ Setoid.ker f x y :=
  ⟨fun h => le_antisymm h.1 h.2, fun h =>
    ⟨le_of_eq (Setoid.ker_def.mp h), le_of_eq (Setoid.ker_def.mp h).symm⟩⟩

theorem answers_grow {d e : D} (h : d ≤ e) :
    answers R (cone f d) ⊆ answers R (cone f e) :=
  answers_antitone R (fun _ hy => le_trans h hy)

theorem exact_of_provisional (h : ∀ x, Face R (cone f (f x))) :
    Sufficient R (Setoid.ker f) :=
  fun x => face_down (h x) (fun _ hy => le_of_eq (Setoid.ker_def.mp hy))

/-- A relation of possible continuations is determined by the tasks
certified at each point. A single-action membership test suffices. -/
theorem all_tasks_iff {E : Type*} [PartialOrder E] (g : X → E) (x : X) :
    cone g (g x) ⊆ cone f (f x) ↔
      ∀ T : X → Unit → Prop, Face T (cone f (f x)) → Face T (cone g (g x)) := by
  constructor
  · exact fun h _ hf => face_down hf h
  · intro h
    have h₁ : Face (fun y (_ : Unit) => y ∈ cone f (f x)) (cone f (f x)) :=
      face_iff.mpr ⟨(), fun _ hy => hy⟩
    obtain ⟨_, ha⟩ := face_iff.mp (h _ h₁)
    exact fun _ hy => ha _ hy

/-- A least upper bound of partial readings leaves exactly the intersection
of the worlds consistent with each reading. -/
theorem cone_lub {ι : Type*} (d : ι → D) {b : D} (h : IsLUB (Set.range d) b) :
    cone f b = ⋂ i, cone f (d i) := by
  ext x
  rw [Set.mem_iInter]
  exact ⟨fun hx i => le_trans (h.1 (Set.mem_range_self i)) hx,
    fun hx => h.2 (by rintro _ ⟨i, rfl⟩; exact hx i)⟩

end Order

theorem exact_does_not_imply_provisional :
    Sufficient (fun x a : ℕ => x = a) (Setoid.ker (id : ℕ → ℕ)) ∧
    ¬ Face (fun x a : ℕ => x = a) (cone id 0) := by
  constructor
  · exact fun x => face_iff.mpr ⟨x, fun _ hy => (Setoid.ker_def.mp hy).symm⟩
  · intro h
    obtain ⟨a, ha⟩ := face_iff.mp h
    exact Nat.zero_ne_one ((ha 0 (Nat.zero_le 0)).trans (ha 1 (Nat.zero_le 1)).symm)

/-- The exclusion test also applies to inconsistent evidence. -/
theorem safe_iff (a : A) (K : Set X) :
    a ∈ answers R K ↔ {x | ¬ R x a} ∩ K = ∅ := by
  rw [mem_answers, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h x hx => hx.1 (h x hx.2), fun h x hx => by
    by_contra hn
    exact h x ⟨hn, hx⟩⟩

section Compact
variable [TopologicalSpace X] (a : A)

/-- Exact characterization for unrestricted families of closed evidence sets.
The index type has the same universe as X, as in Mathlib's subcover criterion. -/
theorem compact_iff_finite_evidence :
    IsCompact {x | ¬ R x a} ↔
      ∀ {ι : Type u} (K : ι → Set X), (∀ i, IsClosed (K i)) →
        a ∈ answers R (⋂ i, K i) →
        ∃ s : Finset ι, a ∈ answers R (⋂ i ∈ s, K i) := by
  simp only [isCompact_iff_finite_subfamily_closed, safe_iff]

/-- Along a directed refinement, a fixed safe action has a witnessing stage. -/
theorem stage_of_limit {ι : Type*} [Nonempty ι] (K : ι → Set X)
    (hc : IsCompact {x | ¬ R x a}) (hk : ∀ i, IsClosed (K i))
    (hd : Directed (· ⊇ ·) K) (h : a ∈ answers R (⋂ i, K i)) :
    ∃ i, a ∈ answers R (K i) := by
  obtain ⟨i, hi⟩ := hc.elim_directed_family_closed K hk ((safe_iff R a _).mp h) hd
  exact ⟨i, (safe_iff R a _).mpr hi⟩

/-- A surviving world prevents vacuous certification. -/
theorem operational_stage {ι : Type*} [Nonempty ι] (K : ι → Set X)
    (hc : ∀ b, IsCompact {x | ¬ R x b}) (hk : ∀ i, IsClosed (K i))
    (hd : Directed (· ⊇ ·) K) (h : Operational R (⋂ i, K i)) :
    ∃ i, Operational R (K i) := by
  obtain ⟨⟨x,hx⟩, b,hb⟩ := h
  obtain ⟨i,hi⟩ := stage_of_limit R b K (hc b) hk hd hb
  exact ⟨i, ⟨x, Set.mem_iInter.mp hx i⟩, b, hi⟩

/-- With closed evidence cones and compact failure set, certification of
an action commutes with the limit of directed observations. -/
theorem certify_lub [PartialOrder D] (f : X → D) {ι : Type*} [Nonempty ι]
    (d : ι → D) (hd : Directed (· ≤ ·) d) {b : D} (hb : IsLUB (Set.range d) b)
    (hc : IsCompact {x | ¬ R x a}) (hk : ∀ i, IsClosed (cone f (d i))) :
    a ∈ answers R (cone f b) ↔ ∃ i, a ∈ answers R (cone f (d i)) := by
  constructor
  · rw [cone_lub f d hb]
    apply stage_of_limit R a _ hc hk
    intro i j
    obtain ⟨k,hik,hjk⟩ := hd i j
    exact ⟨k, fun _ hy => le_trans hik hy, fun _ hy => le_trans hjk hy⟩
  · rintro ⟨i,hi⟩
    exact answers_grow R f (hb.1 (Set.mem_range_self i)) hi

end Compact

/-- The surviving alternatives in §3.9, Counterexample 2, after n events. -/
def prefixWorlds (n : ℕ) : Set ℕ := {x | x = 0 ∨ n < x}

theorem limit_only :
    Operational (fun x : ℕ => fun _ : Unit => x = 0) (⋂ n, prefixWorlds n) ∧
    ∀ n, ¬ Face (fun x : ℕ => fun _ : Unit => x = 0) (prefixWorlds n) := by
  constructor
  · refine ⟨⟨0, Set.mem_iInter.mpr fun _ => Or.inl rfl⟩, face_iff.mpr ⟨(), ?_⟩⟩
    intro x hx
    exact (show x = 0 ∨ x < x from Set.mem_iInter.mp hx x).resolve_right (lt_irrefl _)
  · intro n h
    obtain ⟨_, ha⟩ := face_iff.mp h
    exact Nat.succ_ne_zero n (ha (n+1) (Or.inr (Nat.lt_succ_self n)))

end STE.Operational.R22
