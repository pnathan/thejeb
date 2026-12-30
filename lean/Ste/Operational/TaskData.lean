import Ste.Operational.Policies

/-!
The task and the input can both be partially specified. An admissible
action must work on every possible task–input pair, including any
correlations retained by the evidence.
-/
namespace STE.Operational.TaskData

variable {T X A : Type*} (R : T → X → A → Prop)

def joint (p : T × X) (a : A) := R p.1 p.2 a

/-- The tasks are distinguished only by their action profiles on U. -/
def tasksOn (U : Set X) : Setoid T :=
  Setoid.ker (fun t => fun x : U => {a | R t x.val a})

/-- The data are distinguished only by the tasks still under consideration. -/
def dataFor (V : Set T) : Setoid X :=
  Setoid.ker (fun x => fun t : V => {a | R t.val x a})

theorem tasks_restrict {U U' : Set X} (h : U' ⊆ U) : tasksOn R U ≤ tasksOn R U' := by
  intro s t hst
  apply Setoid.ker_def.mpr
  funext x
  exact congrFun (Setoid.ker_def.mp hst) ⟨x.val,h x.property⟩

theorem data_restrict {V V' : Set T} (h : V' ⊆ V) : dataFor R V ≤ dataFor R V' := by
  intro x y hxy
  apply Setoid.ker_def.mpr
  funext t
  exact congrFun (Setoid.ker_def.mp hxy) ⟨t.val,h t.property⟩

/-- Compare two tasks by whether every justified action transfers. -/
theorem task_order (s t : T) (U : Set X) :
    (∀ x ∈ U, ∀ a, R s x a → R t x a) ↔
      ∀ W ⊆ U, answers (R s) W ⊆ answers (R t) W := by
  constructor
  · intro h W hw a ha
    exact mem_answers.mpr fun x hx => h x (hw hx) a (mem_answers.mp ha x hx)
  · intro h x hx a ha
    have hs : a ∈ answers (R s) {x} := mem_answers.mpr (by simpa using ha)
    exact sound_at_world (Set.mem_singleton x) (h {x} (Set.singleton_subset_iff.mpr hx) hs)

theorem rectangle (V : Set T) (U : Set X) (a : A) :
    a ∈ answers (joint R) (V ×ˢ U) ↔ ∀ t ∈ V, a ∈ answers (R t) U := by
  constructor
  · intro h t ht
    exact mem_answers.mpr fun x hx => mem_answers.mp h (t,x) ⟨ht,hx⟩
  · intro h
    exact mem_answers.mpr fun p hp => mem_answers.mp (h p.1 hp.1) p.2 hp.2

/-- A relation on task and data preserves the whole menu iff it refines
the kernel of the joint action profile. -/
theorem preserve_menu (P : Setoid (T × X)) :
    (∀ p, answers (joint R) (cell P p) = {a | joint R p a}) ↔
      P ≤ Setoid.ker (fun p => {a | joint R p a}) := by
  constructor
  · intro h p q hpq
    apply Setoid.ker_def.mpr
    ext a
    exact ⟨fun ha => mem_answers.mp ((h p).symm ▸
      (show a ∈ {a | joint R p a} from ha)) q hpq,
      fun ha => mem_answers.mp ((h q).symm ▸
      (show a ∈ {a | joint R q a} from ha)) p (P.symm' hpq)⟩
  · intro h p
    ext a
    constructor
    · intro ha
      exact mem_answers.mp ha p (P.refl p)
    · intro ha
      apply mem_answers.mpr
      intro q hpq
      change a ∈ {a | joint R q a}
      rw [← (show {a | joint R p a} = {a | joint R q a} from Setoid.ker_def.mp (h hpq))]
      exact ha

/-- Knowing that the selected Boolean function and input match suffices to
evaluate it, even though either projection alone allows both values. -/
def evalTask (t x a : Bool) := a = (t == x)

def matched : Set (Bool × Bool) := {p | p.1 = p.2}

theorem correlation_matters :
    Prod.fst '' matched = Set.univ ∧ Prod.snd '' matched = Set.univ ∧
    Operational (joint evalTask) matched ∧ ¬ Face (joint evalTask) Set.univ := by
  refine ⟨Set.eq_univ_iff_forall.mpr (fun b => ⟨(b,b),rfl,rfl⟩),
    Set.eq_univ_iff_forall.mpr (fun b => ⟨(b,b),rfl,rfl⟩),
    ⟨⟨(true,true),rfl⟩, face_iff.mpr ⟨true, ?_⟩⟩, ?_⟩
  · intro p hp
    change true = (p.1 == p.2)
    rw [show p.1 = p.2 from hp]
    simp
  · intro h
    obtain ⟨a,ha⟩ := face_iff.mp h
    have hf : a = false := ha (true,false) trivial
    have ht : a = true := ha (true,true) trivial
    exact Bool.false_ne_true (hf.symm.trans ht)

end STE.Operational.TaskData
