import Ste.Operational.Basic
import Ste.HellyConsistency
import Mathlib.Data.Set.Finite.Lemmas

namespace STE.Operational
variable {X A : Type*} {R : X → A → Prop}

/-- A nonface all of whose proper subsets have a common action. -/
def Conflict (R : X → A → Prop) (B : Set X) : Prop :=
  ¬ Face R B ∧ ∀ S ⊂ B, Face R S

theorem conflict_antichain {B C : Set X} (hB : Conflict R B) (hC : Conflict R C)
    (h : B ⊆ C) : B = C := by
  by_contra hn
  exact hB.1 (hC.2 B (Set.ssubset_iff_subset_ne.mpr ⟨h, hn⟩))

theorem exists_conflict {S : Set X} (hS : S.Finite) (hn : ¬ Face R S) :
    ∃ B ⊆ S, Conflict R B := by
  classical
  let D : Set (Set X) := {B | B ⊆ S ∧ ¬ Face R B}
  have hD : D.Finite := hS.powerset.subset (fun _ h => h.1)
  obtain ⟨B, hB, hmin⟩ := Set.exists_min_image D Set.ncard hD ⟨S, Set.Subset.rfl, hn⟩
  refine ⟨B, hB.1, hB.2, ?_⟩
  intro C hCB
  by_contra hc
  have hle := hmin C ⟨hCB.subset.trans hB.1, hc⟩
  have hlt := Set.ncard_lt_ncard hCB (hS.subset hB.1)
  omega

theorem face_iff_no_conflict {S : Set X} (hS : S.Finite) :
    Face R S ↔ ¬ ∃ B ⊆ S, Conflict R B := by
  constructor
  · rintro h ⟨B, hBS, hB⟩
    exact hB.1 (face_down h hBS)
  · intro h
    by_contra hn
    exact h (exists_conflict hS hn)

/-- Every finite family is decided by its subfamilies of size at most h. -/
def HellyAt (R : X → A → Prop) (h : ℕ) : Prop :=
  ∀ S : Set X, S.Finite → (∀ C ⊆ S, C.Finite → C.ncard ≤ h → Face R C) → Face R S

theorem helly_bounds_conflicts {h : ℕ} (hh : HellyAt R h) {B : Set X}
    (hf : B.Finite) (hB : Conflict R B) : B.ncard ≤ h := by
  by_contra! hn
  apply hB.1
  apply hh B hf
  intro C hCB _ hc
  apply hB.2 C
  exact Set.ssubset_iff_subset_ne.mpr ⟨hCB, fun e => by subst C; omega⟩

theorem bounded_conflicts_helly {h : ℕ}
    (hb : ∀ B : Set X, B.Finite → Conflict R B → B.ncard ≤ h) : HellyAt R h := by
  intro S hf hs
  by_contra hn
  obtain ⟨B,hBS,hB⟩ := exists_conflict hf hn
  exact hB.1 (hs B hBS (hf.subset hBS) (hb B (hf.subset hBS) hB))

theorem helly_iff_bounded_conflicts (h : ℕ) : HellyAt R h ↔
    ∀ B : Set X, B.Finite → Conflict R B → B.ncard ≤ h :=
  ⟨fun hh _ hf hc => helly_bounds_conflicts hh hf hc, bounded_conflicts_helly⟩

theorem helly_bridge [Finite X] {h : ℕ} (hh : HellyAt R h) :
    STE.HasHelly (fun x => {a | R x a}) h := by
  intro hk
  have hf : Face R Set.univ := hh Set.univ (Set.toFinite _) (by
    intro C _ hC hc
    have hc' : hC.toFinset.card ≤ h := by simpa [Set.ncard_eq_toFinset_card C hC] using hc
    have := hk hC.toFinset hc'
    apply face_iff.mpr
    obtain ⟨a,ha⟩ := this
    refine ⟨a, ?_⟩
    intro x hx
    exact Set.mem_iInter₂.mp ha x (hC.mem_toFinset.mpr hx))
  obtain ⟨a,ha⟩ := face_iff.mp hf
  exact ⟨a, Set.mem_iInter.mpr fun x => ha x (Set.mem_univ x)⟩

theorem boundary_faces {B S : Set X} (hB : Conflict R B) (hSB : S ⊆ B) :
    Face R S ↔ S ≠ B := by
  constructor
  · intro hs he
    subst S
    exact hB.1 hs
  · intro hn
    exact hB.2 S (Set.ssubset_iff_subset_ne.mpr ⟨hSB, hn⟩)

theorem conflict_empty_iff : Conflict R ∅ ↔ IsEmpty A := by
  rw [Conflict, face_empty_iff]
  constructor
  · intro h
    exact not_nonempty_iff.mp h.1
  · intro h
    refine ⟨not_nonempty_iff.mpr h, ?_⟩
    intro S hs
    exact (hs.not_ge (Set.empty_subset S)).elim

theorem singleton_face_of_conflict {B : Set X} (hB : Conflict R B) {x : X}
    (hx : x ∈ B) (hne : B ≠ {x}) : Face R {x} :=
  (boundary_faces hB (Set.singleton_subset_iff.mpr hx)).mpr hne.symm

end STE.Operational
