import Ste.Operational.Policies

/-!
# Greatest sufficient observations

Compatibility of pairs determines a greatest sufficient observation exactly
when the compatibility neighborhood of each world admits a common action.
-/

namespace STE.Operational

variable {X : Type*} {A : Type*} {R : X → A → Prop}

/-- Two worlds are compatible if a single action serves both. -/
def Compat (R : X → A → Prop) (x y : X) : Prop :=
  Face R {x, y}

theorem compatible (R : X → A → Prop) (x y : X) : Compat R x y ↔ Compat R y x := by
  unfold Compat
  rw [Set.pair_comm]

theorem sufficient_rel_compat {P : Setoid X} (h : Sufficient R P) {x y : X}
    (hxy : P.r x y) : Compat R x y := by
  apply face_down (h x)
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact P.refl _
  · exact hxy

/-- The observation that identifies just the chosen pair of worlds. -/
noncomputable def pair_partition (x y : X) : Setoid X := by
  classical
  exact Setoid.ker fun z => if z = y then x else z

theorem pair_partition_rel (x y a b : X) :
    (pair_partition x y).r a b ↔ a = b ∨ a ∈ ({x, y} : Set X) ∧ b ∈ ({x, y} : Set X) := by
  classical
  change (if a = y then x else a) = (if b = y then x else b) ↔ _
  by_cases ha : a = y <;> by_cases hb : b = y <;>
    simp only [ha, hb, if_true, if_false, Set.mem_insert_iff, Set.mem_singleton_iff] <;> grind

theorem pair_partition_same (x y : X) : (pair_partition x y).r x y :=
  (pair_partition_rel x y x y).mpr (Or.inr ⟨by simp, by simp⟩)

theorem pair_cell (x y z : X) :
    cell (pair_partition x y) z ⊆ {x, y} ∨ cell (pair_partition x y) z = {z} := by
  by_cases hz : z ∈ ({x, y} : Set X)
  · left
    intro w hw
    rcases (pair_partition_rel x y z w).mp hw with rfl | h
    · exact hz
    · exact h.2
  · right
    ext w
    change (pair_partition x y).r z w ↔ w ∈ ({z} : Set X)
    rw [pair_partition_rel]
    simp [hz, eq_comm]

theorem pair_sufficient (h : ∀ z, Face R {z}) {x y : X} (hxy : Compat R x y) :
    Sufficient R (pair_partition x y) := by
  intro z
  rcases pair_cell x y z with hz | hz
  · exact face_down hxy hz
  · rw [hz]
    exact h z

theorem greatest_forces_compat {P : Setoid X} (h : IsGreatest {Q | Sufficient R Q} P)
    (x y : X) : P.r x y ↔ Compat R x y := by
  have hp : Sufficient R P := h.1
  refine ⟨sufficient_rel_compat hp, fun hxy => ?_⟩
  have singleton (z : X) : Face R {z} := by
    apply face_down (hp z)
    intro w hw
    have hwz : w = z := Set.mem_singleton_iff.mp hw
    subst w
    exact P.refl z
  have hle : pair_partition x y ≤ P := h.2 (pair_sufficient singleton hxy)
  exact hle (pair_partition_same x y)

theorem star_trans (h : ∀ x, Face R {y | Compat R x y}) :
    ∀ ⦃x y z⦄, Compat R x y → Compat R y z → Compat R x z := by
  intro x y z hxy hyz
  apply face_down (h y)
  intro w hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
  rcases hw with rfl | rfl
  · exact (compatible R _ _).mp hxy
  · exact hyz

theorem greatest_iff_stars (h : ∀ x, Face R {x}) :
    (∃ P, IsGreatest {Q | Sufficient R Q} P) ↔ ∀ x, Face R {y | Compat R x y} := by
  constructor
  · rintro ⟨P, hp⟩ x
    have hcell : cell P x = {y | Compat R x y} := Set.ext (greatest_forces_compat hp x)
    rw [← hcell]
    exact hp.1 x
  · intro hstars
    let P : Setoid X :=
      ⟨Compat R, ⟨fun x => by simpa [Compat] using h x,
        fun hxy => (compatible R _ _).mp hxy, fun hxy hyz => star_trans hstars hxy hyz⟩⟩
    exact ⟨P, hstars, fun Q hQ _ _ hxy => sufficient_rel_compat hQ hxy⟩

theorem query_greatest (q : X → A) :
    IsGreatest {P | Sufficient (fun x a => q x = a) P} (Setoid.ker q) :=
  ⟨(query_sufficient q _).mpr le_rfl, fun P hP => (query_sufficient q P).mp hP⟩

theorem triangle_counterexample :
    (∀ x y : Fin 3, Compat (fun x a => a ≠ x) x y) ∧
      ¬ ∃ P : Setoid (Fin 3), IsGreatest {Q | Sufficient (fun x a => a ≠ x) Q} P := by
  have hchoices : ∀ x y : Fin 3, ∃ a : Fin 3, a ≠ x ∧ a ≠ y := by decide
  have hpairs (x y : Fin 3) : Compat (fun x a => a ≠ x) x y := by
    obtain ⟨a, hx, hy⟩ := hchoices x y
    exact face_iff.mpr ⟨a, by simpa using And.intro hx hy⟩
  refine ⟨hpairs, ?_⟩
  rintro ⟨P, hp⟩
  have hall (x y : Fin 3) : P.r x y := (greatest_forces_compat hp x y).mpr (hpairs x y)
  have hface : Face (fun x a : Fin 3 => a ≠ x) (cell P 0) := hp.1 0
  obtain ⟨a, ha⟩ := face_iff.mp hface
  exact ha a (hall 0 a) rfl

end STE.Operational
