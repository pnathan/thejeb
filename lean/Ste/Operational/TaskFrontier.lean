import Ste.Operational.TaskSupport
import Ste.Operational.LeastInformation

/-!
# When do two observers have a coarsest sufficient pair?

The decoder needs one common action per occupied rectangle. The test uses
two families of one-sided policies. A valid task policy sees the datum
exactly. A valid data policy sees the task exactly. Testing the product
of their compatibility neighborhoods detects both intra-axis conflicts
and conflicts between simultaneous merges.
-/
namespace STE.Operational.TaskData

variable {T X A : Type*} (R : T → X → A → Prop) (C : Set (T × X))

def taskPolicy (t : T) (f : X → A) : Prop := ∀ x, (t,x) ∈ C → R t x (f x)
def dataPolicy (x : X) (f : T → A) : Prop := ∀ t, (t,x) ∈ C → R t x (f t)

def Safe (P : Setoid T) (Q : Setoid X) : Prop :=
  Sufficient (fun p : C => joint R p.val) (supported C P Q)

/-- Empty rectangles impose no constraint on the decoder's default action. -/
theorem safe_iff_blocks [Nonempty A] (P : Setoid T) (Q : Setoid X) :
    Safe R C P Q ↔ ∀ t x, ∃ a, ∀ s y, P.r t s → Q.r x y → (s,y) ∈ C → R s y a := by
  constructor
  · intro h t x
    by_cases e : ∃ s y, P.r t s ∧ Q.r x y ∧ (s,y) ∈ C
    · obtain ⟨s,y,ht,hx,hs⟩ := e
      obtain ⟨a,ha⟩ := face_iff.mp (h ⟨(s,y),hs⟩)
      exact ⟨a,fun u v hu hv hc => ha ⟨(u,v),hc⟩
        ⟨P.trans' (P.symm' ht) hu, Q.trans' (Q.symm' hx) hv⟩⟩
    · exact ⟨Classical.arbitrary A, fun s y hs hy hc => (e ⟨s,y,hs,hy,hc⟩).elim⟩
  · intro h p
    obtain ⟨a,ha⟩ := h p.val.1 p.val.2
    exact face_iff.mpr ⟨a,fun q hq => ha q.val.1 q.val.2 hq.1 hq.2 q.property⟩

variable [Nonempty A]

theorem task_alone (P : Setoid T) :
    Safe R C P ⊥ ↔ Sufficient (taskPolicy R C) P := by
  rw [safe_iff_blocks]
  constructor
  · intro h t
    choose f hf using h t
    exact face_iff.mpr ⟨f,fun s hs y => hf y s y hs rfl⟩
  · intro h t x
    obtain ⟨f,hf⟩ := face_iff.mp (h t)
    exact ⟨f x,fun s y hs (hy : x = y) => by subst y; exact hf s hs x⟩

theorem data_alone (Q : Setoid X) :
    Safe R C ⊥ Q ↔ Sufficient (dataPolicy R C) Q := by
  rw [safe_iff_blocks]
  constructor
  · intro h x
    choose f hf using fun t => h t x
    exact face_iff.mpr ⟨f,fun y hy s => hf s s y rfl hy⟩
  · intro h t x
    obtain ⟨f,hf⟩ := face_iff.mp (h x)
    exact ⟨f t,fun s y (hs : t = s) hy => by subst s; exact hf y hy t⟩

omit [Nonempty A] in
theorem safe_refine {P P' : Setoid T} {Q Q' : Setoid X}
    (hP : P' ≤ P) (hQ : Q' ≤ Q) (h : Safe R C P Q) : Safe R C P' Q' :=
  sufficient_refine (P := supported C P' Q') (Q := supported C P Q)
    (fun _ _ hxy => ⟨hP hxy.1,hQ hxy.2⟩) h

theorem one_sided_greatest {m : Setoid T × Setoid X}
    (hm : IsGreatest {pq : Setoid T × Setoid X | Safe R C pq.1 pq.2} m) :
    IsGreatest {P | Sufficient (taskPolicy R C) P} m.1 ∧
    IsGreatest {Q | Sufficient (dataPolicy R C) Q} m.2 := by
  exact ⟨⟨(task_alone R C _).mp (safe_refine R C le_rfl bot_le hm.1),
    fun P hp => (@hm.2 (P,⊥) ((task_alone R C _).mpr hp)).1⟩,
    ⟨(data_alone R C _).mp (safe_refine R C bot_le le_rfl hm.1),
    fun Q hq => (@hm.2 (⊥,Q) ((data_alone R C _).mpr hq)).2⟩⟩

/-- A direct test without quantifying over possible partitions. -/
def StarTest : Prop :=
  ∀ t x, ∃ a, ∀ s y, Compat (taskPolicy R C) t s →
    Compat (dataPolicy R C) x y → (s,y) ∈ C → R s y a

theorem greatest_safe_iff (hv : ∀ t x, (t,x) ∈ C → ∃ a, R t x a) :
    (∃ m, IsGreatest {pq : Setoid T × Setoid X | Safe R C pq.1 pq.2} m) ↔ StarTest R C := by
  have hd : Safe R C ⊥ ⊥ := by
    intro p
    obtain ⟨a,ha⟩ := hv _ _ p.property
    apply face_iff.mpr
    refine ⟨a,fun q hq => ?_⟩
    have he : p = q := Subtype.ext (Prod.ext hq.1 hq.2)
    subst q
    exact ha
  have ht : ∀ t, Face (taskPolicy R C) {t} := fun t =>
    face_down ((task_alone R C _).mp hd t) (Set.singleton_subset_iff.mpr rfl)
  have hx : ∀ x, Face (dataPolicy R C) {x} := fun x =>
    face_down ((data_alone R C _).mp hd x) (Set.singleton_subset_iff.mpr rfl)
  constructor
  · rintro ⟨m,hm⟩ t x
    obtain ⟨hp,hq⟩ := one_sided_greatest R C hm
    obtain ⟨a,ha⟩ := (safe_iff_blocks R C _ _).mp hm.1 t x
    exact ⟨a,fun s y hs hy => ha s y ((greatest_forces_compat hp t s).mpr hs)
      ((greatest_forces_compat hq x y).mpr hy)⟩
  · intro h
    have rt (t : T) : Compat (taskPolicy R C) t t := by simpa [Compat] using ht t
    have rx (x : X) : Compat (dataPolicy R C) x x := by simpa [Compat] using hx x
    have ts : ∀ t, Face (taskPolicy R C) {s | Compat (taskPolicy R C) t s} := by
      intro t
      choose f hf using h t
      exact face_iff.mpr ⟨f,fun s hs y => hf y s y hs (rx y)⟩
    have xs : ∀ x, Face (dataPolicy R C) {y | Compat (dataPolicy R C) x y} := by
      intro x
      choose f hf using fun t => h t x
      exact face_iff.mpr ⟨f,fun y hy s => hf s s y (rt s) hy⟩
    obtain ⟨P,hp⟩ := (greatest_iff_stars ht).mpr ts
    obtain ⟨Q,hq⟩ := (greatest_iff_stars hx).mpr xs
    refine ⟨(P,Q),(safe_iff_blocks R C P Q).mpr ?_,?_⟩
    · intro t x
      obtain ⟨a,ha⟩ := h t x
      exact ⟨a,fun s y hs hy => ha s y ((greatest_forces_compat hp t s).mp hs)
        ((greatest_forces_compat hq x y).mp hy)⟩
    · intro pq hPQ
      exact ⟨hp.2 ((task_alone R C _).mp (safe_refine R C le_rfl bot_le hPQ)),
        hq.2 ((data_alone R C _).mp (safe_refine R C bot_le le_rfl hPQ))⟩

end STE.Operational.TaskData
