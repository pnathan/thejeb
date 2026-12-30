import Ste.Operational.TaskData

/-! Menu-preserving separate observations on correlated task-data support. -/
namespace STE.Operational.TaskData

variable {T X A : Type*} (R : T → X → A → Prop) (C : Set (T × X))

def menu (p : T × X) : Set A := {a | joint R p a}

/-- The observation relation induced on the supported pairs. -/
def supported (P : Setoid T) (Q : Setoid X) : Setoid C :=
  Setoid.comap (fun p : C => p.val.1) P ⊓ Setoid.comap (fun p : C => p.val.2) Q

/-- Every supported observation cell has exactly the menu of its representative. -/
def Preserves (P : Setoid T) (Q : Setoid X) : Prop :=
  ∀ p : C, answers (fun q : C => joint R q.val) (cell (supported C P Q) p) = menu R p.val

/-- No two supported pairs with different menus are identified on both sides. -/
def Separates (P : Setoid T) (Q : Setoid X) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, menu R p ≠ menu R q → ¬ P.r p.1 q.1 ∨ ¬ Q.r p.2 q.2

theorem preserves_iff_separates (P : Setoid T) (Q : Setoid X) :
    Preserves R C P Q ↔ Separates R C P Q := by
  classical
  constructor
  · intro h p hp q hq hne
    by_contra hn
    have hP : P.r p.1 q.1 := by tauto
    have hQ : Q.r p.2 q.2 := by tauto
    have hm : menu R p = menu R q := by
      ext a
      constructor
      · intro ha
        have ha' : a ∈ answers (fun q : C => joint R q.val)
            (cell (supported C P Q) ⟨p,hp⟩) := (h ⟨p,hp⟩).symm ▸ ha
        exact mem_answers.mp ha' ⟨q,hq⟩ ⟨hP,hQ⟩
      · intro ha
        have ha' : a ∈ answers (fun q : C => joint R q.val)
            (cell (supported C P Q) ⟨q,hq⟩) := (h ⟨q,hq⟩).symm ▸ ha
        exact mem_answers.mp ha' ⟨p,hp⟩ ⟨P.symm' hP,Q.symm' hQ⟩
    exact hne hm
  · intro h p
    ext a
    constructor
    · intro ha
      exact mem_answers.mp ha p ((supported C P Q).refl p)
    · intro ha
      apply mem_answers.mpr
      intro q hq
      have hm : menu R p.val = menu R q.val := by
        by_contra hn
        have hs := h p.val p.property q.val q.property hn
        exact hs.elim (fun hn => hn hq.1) (fun hn => hn hq.2)
      change a ∈ menu R q.val
      exact hm ▸ ha

theorem task_necessary {P : Setoid T} {Q : Setoid X} (h : Preserves R C P Q)
    {s t : T} {x : X} (hs : (s,x) ∈ C) (ht : (t,x) ∈ C)
    (hne : menu R (s,x) ≠ menu R (t,x)) : ¬ P.r s t := by
  have hc := (preserves_iff_separates R C P Q).mp h (s,x) hs (t,x) ht hne
  exact hc.resolve_right (not_not_intro (Q.refl x))

theorem data_necessary {P : Setoid T} {Q : Setoid X} (h : Preserves R C P Q)
    {x y : X} {t : T} (hx : (t,x) ∈ C) (hy : (t,y) ∈ C)
    (hne : menu R (t,x) ≠ menu R (t,y)) : ¬ Q.r x y := by
  have hc := (preserves_iff_separates R C P Q).mp h (t,x) hx (t,y) hy hne
  exact hc.resolve_left (not_not_intro (P.refl t))

/-- The largest relations occurring on either side of an admissible pair. -/
def taskSup : Setoid T := sSup {P | ∃ Q, Preserves R C P Q}
def dataSup : Setoid X := sSup {Q | ∃ P, Preserves R C P Q}

theorem greatest_iff :
    (∃ P Q, Preserves R C P Q ∧ ∀ P' Q', Preserves R C P' Q' → P' ≤ P ∧ Q' ≤ Q) ↔
      Preserves R C (taskSup R C) (dataSup R C) := by
  constructor
  · rintro ⟨P,Q,h,hmax⟩
    have hp : taskSup R C ≤ P := sSup_le (by rintro P' ⟨Q',h'⟩; exact (hmax P' Q' h').1)
    have hq : dataSup R C ≤ Q := sSup_le (by rintro Q' ⟨P',h'⟩; exact (hmax P' Q' h').2)
    apply (preserves_iff_separates R C _ _).mpr
    intro p hpC q hqC hne
    have hc := (preserves_iff_separates R C P Q).mp h p hpC q hqC hne
    exact hc.elim (fun hn => Or.inl (fun h => hn (hp h))) (fun hn => Or.inr (fun h => hn (hq h)))
  · intro h
    exact ⟨taskSup R C, dataSup R C, h, fun P Q hPQ =>
      ⟨le_sSup ⟨Q,hPQ⟩, le_sSup ⟨P,hPQ⟩⟩⟩

/-- On the diagonal, each task has exactly one required Boolean answer. -/
def diagonalAnswer (t _ a : Bool) : Prop := a = t

def diagonalSupport : Set (Bool × Bool) := {p | p.1 = p.2}

theorem diagonal_deterministic (t x : Bool) : ∃! a, diagonalAnswer t x a :=
  ⟨t, rfl, fun _ h => h⟩

theorem diagonal_task_forgotten : Preserves diagonalAnswer diagonalSupport ⊤ ⊥ := by
  apply (preserves_iff_separates diagonalAnswer diagonalSupport _ _).mpr
  intro p hp q hq hne
  right
  intro h
  have he : p.2 = q.2 := h
  apply hne
  have hp' : p.1 = p.2 := hp
  have hq' : q.1 = q.2 := hq
  have ht : p.1 = q.1 := hp'.trans (he.trans hq'.symm)
  ext a
  change (a = p.1) ↔ (a = q.1)
  rw [ht]

theorem diagonal_data_forgotten : Preserves diagonalAnswer diagonalSupport ⊥ ⊤ := by
  apply (preserves_iff_separates diagonalAnswer diagonalSupport _ _).mpr
  intro p hp q hq hne
  left
  intro h
  have ht : p.1 = q.1 := h
  apply hne
  ext a
  change (a = p.1) ↔ (a = q.1)
  rw [ht]

theorem diagonal_both_forgotten_fails : ¬ Preserves diagonalAnswer diagonalSupport ⊤ ⊤ := by
  intro h
  have hd : menu diagonalAnswer (false,false) ≠ menu diagonalAnswer (true,true) := by
    intro he
    have hm : false ∈ menu diagonalAnswer (false,false) := rfl
    have : false ∈ menu diagonalAnswer (true,true) := he ▸ hm
    exact Bool.false_ne_true this
  have hs := (preserves_iff_separates diagonalAnswer diagonalSupport _ _).mp h
    (false,false) rfl (true,true) rfl hd
  exact hs.elim (fun hn => hn trivial) (fun hn => hn trivial)

theorem diagonal_no_greatest :
    ¬ ∃ P Q, Preserves diagonalAnswer diagonalSupport P Q ∧
      ∀ P' Q', Preserves diagonalAnswer diagonalSupport P' Q' → P' ≤ P ∧ Q' ≤ Q := by
  rintro ⟨P,Q,h,hmax⟩
  have hp : P = ⊤ := top_le_iff.mp (hmax ⊤ ⊥ diagonal_task_forgotten).1
  have hq : Q = ⊤ := top_le_iff.mp (hmax ⊥ ⊤ diagonal_data_forgotten).2
  rw [hp,hq] at h
  exact diagonal_both_forgotten_fails h

end STE.Operational.TaskData
