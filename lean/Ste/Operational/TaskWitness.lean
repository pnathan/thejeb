import Ste.Operational.TaskFrontier
import Mathlib.Topology.Compactness.Compact

/-!
# Finite evidence of nonexistence of a coarsest pair

For compact actions and closed valid menus, failure on C is witnessed
by a finite subtable D. The failure persists on every E between D and C,
even though changing support need not preserve existence in general.
-/
namespace STE.Operational.TaskData

variable {T X A : Type*} (R : T → X → A → Prop) (C : Set (T × X))

def HasCoarsest : Prop :=
  ∃ m, IsGreatest {pq : Setoid T × Setoid X | Safe R C pq.1 pq.2} m

def neighborhoodPairs (t : T) (x : X) : Set (T × X) :=
  {p | p ∈ C ∧ Compat (taskPolicy R C) t p.1 ∧ Compat (dataPolicy R C) x p.2}

theorem star_iff_faces :
    StarTest R C ↔ ∀ t x, Face (joint R) (neighborhoodPairs R C t x) := by
  constructor
  · intro h t x
    obtain ⟨a, ha⟩ := h t x
    exact face_iff.mpr ⟨a, fun p hp => ha _ _ hp.2.1 hp.2.2 hp.1⟩
  · intro h t x
    obtain ⟨a, ha⟩ := face_iff.mp (h t x)
    exact ⟨a, fun s y hs hy hc => ha (s,y) ⟨hc, hs, hy⟩⟩

theorem retain_pairs {E : Set (T × X)} (he : E ⊆ C) (t : T) (x : X) :
    E ∩ neighborhoodPairs R C t x ⊆ neighborhoodPairs R E t x := by
  rintro p ⟨hp, _, ht, hx⟩
  obtain ⟨f,hf⟩ := face_iff.mp ht
  obtain ⟨g,hg⟩ := face_iff.mp hx
  exact ⟨hp, face_iff.mpr ⟨f,fun s hs y hy => hf s hs y (he hy)⟩,
    face_iff.mpr ⟨g,fun y hy s hs => hg y hy s (he hs)⟩⟩

theorem finite_nonface [TopologicalSpace A] [CompactSpace A]
    (hcl : ∀ p ∈ C, IsClosed (menu R p)) (hn : ¬ Face (joint R) C) :
    ∃ D ⊆ C, D.Finite ∧ ¬ Face (joint R) D := by
  classical
  have he : (Set.univ ∩ ⋂ p : C, menu R p.val) = (∅ : Set A) := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact hn (face_iff.mpr ⟨a,fun p hp => Set.mem_iInter.mp ha.2 (⟨p,hp⟩ : C)⟩)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subfamily_closed
    (fun p : C => menu R p.val) (fun p => hcl p.val p.property) he
  refine ⟨Subtype.val '' (s : Set C), ?_, s.finite_toSet.image _, ?_⟩
  · rintro _ ⟨p,_,rfl⟩
    exact p.property
  · intro h
    obtain ⟨a,ha⟩ := face_iff.mp h
    exact (Set.eq_empty_iff_forall_notMem.mp hs a)
      ⟨trivial, Set.mem_iInter.mpr fun p =>
        Set.mem_iInter.mpr fun hp => ha p.val ⟨p,hp,rfl⟩⟩

theorem finite_obstruction [Nonempty A] [TopologicalSpace A] [CompactSpace A]
    (hv : ∀ t x, (t,x) ∈ C → ∃ a, R t x a)
    (hcl : ∀ p ∈ C, IsClosed (menu R p)) :
    ¬ HasCoarsest R C ↔
    ∃ D ⊆ C, D.Finite ∧ ∀ E, D ⊆ E → E ⊆ C → ¬ HasCoarsest R E := by
  constructor
  · intro h
    have hs : ¬ ∀ t x, Face (joint R) (neighborhoodPairs R C t x) :=
      fun hh => h ((greatest_safe_iff R C hv).mpr ((star_iff_faces R C).mpr hh))
    obtain ⟨t, ht⟩ := not_forall.mp hs
    obtain ⟨x, hx⟩ := not_forall.mp ht
    obtain ⟨D,hd,hfin,hn⟩ := finite_nonface R _ (fun p hp => hcl p hp.1) hx
    refine ⟨D, fun _ hy => (hd hy).1, hfin, ?_⟩
    intro E hDE hEC hg
    have se := (greatest_safe_iff R E (fun s y hy => hv s y (hEC hy))).mp hg
    apply hn
    apply face_down ((star_iff_faces R E).mp se t x)
    exact fun _ hy => retain_pairs R C hEC t x ⟨hDE hy,hd hy⟩
  · rintro ⟨_, hd, _, h⟩
    exact h C hd Set.Subset.rfl

end STE.Operational.TaskData
