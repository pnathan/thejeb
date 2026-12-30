import Ste.Operational.Literature.R02.Processes

/-! Deterministic finite-state letter transducers and finite runs. -/
namespace STE.Operational.Shannon

universe u v w s t

/-- One transition consumes one input letter and emits one output letter. -/
structure Transducer (A : Type u) (B : Type v) where
  State : Type s
  stateFinite : Fintype State
  initial : State
  step : State → A → State × B

namespace Transducer
variable {A : Type u} {B : Type v} {C : Type w} (M : Transducer.{u,v,s} A B)

/-- Run from an arbitrary state; the returned pair is final state and output. -/
def runFrom : M.State → List A → M.State × List B
  | q, [] => (q, [])
  | q, a :: xs =>
    let (q', b) := M.step q a
    let (q'', ys) := runFrom q' xs
    (q'', b :: ys)

def run (xs : List A) : M.State × List B := M.runFrom M.initial xs
def output (xs : List A) : List B := (M.run xs).2

theorem runFrom_append (q : M.State) (xs ys : List A) :
    M.runFrom q (xs ++ ys) =
      let r := M.runFrom q xs
      let s := M.runFrom r.1 ys
      (s.1, r.2 ++ s.2) := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.cons_append, runFrom]
    cases h : M.step q a with
    | mk q' b =>
      rw [ih]

theorem output_length_from (q : M.State) (xs : List A) : (M.runFrom q xs).2.length = xs.length := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih =>
    simpa only [runFrom, List.length_cons] using congrArg Nat.succ (ih (M.step q a).1)

theorem output_length (xs : List A) : (M.output xs).length = xs.length :=
  M.output_length_from M.initial xs

theorem prefix_output (xs ys : List A) : M.output xs <+: M.output (xs ++ ys) := by
  change (M.runFrom M.initial xs).2 <+: (M.runFrom M.initial (xs ++ ys)).2
  rw [runFrom_append]
  exact List.prefix_append _ _

/-- The finite-word prefix used by prefix laws is exactly list truncation. -/
theorem ofFn_wordPrefix {m n : ℕ} (h : m ≤ n) (x : Word A n) :
    List.ofFn (wordPrefix h x) = (List.ofFn x).take m := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_take, wordPrefix]
    rfl

theorem word_prefix_output {m n : ℕ} (h : m ≤ n) (x : Word A n) :
    M.output (List.ofFn (wordPrefix h x)) <+: M.output (List.ofFn x) := by
  rw [ofFn_wordPrefix]
  have hp := M.prefix_output ((List.ofFn x).take m) ((List.ofFn x).drop m)
  simpa using hp

/-- The output of an n-letter run, reindexed as a length-n word. -/
def wordOutput {n : ℕ} (x : Word A n) : Word B n := fun i =>
  (M.output (List.ofFn x)).get ⟨i.val, by simp [M.output_length, i.isLt]⟩

theorem ofFn_wordOutput {n : ℕ} (x : Word A n) :
    List.ofFn (M.wordOutput x) = M.output (List.ofFn x) := by
  apply List.ext_getElem
  · simp [M.output_length]
  · intro i hi hj
    simp [wordOutput, List.get_eq_getElem]

theorem wordOutput_prefix {m n : ℕ} (h : m ≤ n) (x : Word A n) :
    M.wordOutput (wordPrefix h x) = wordPrefix h (M.wordOutput x) := by
  apply List.ofFn_inj.mp
  rw [ofFn_wordOutput, ofFn_wordPrefix h (M.wordOutput x), ofFn_wordOutput]
  have hp := (List.prefix_iff_eq_take).mp (M.word_prefix_output h x)
  simpa [M.output_length] using hp

/-- Pipeline composition keeps both component states. -/
def comp (N : Transducer.{v,w,t} B C) : Transducer.{u,w,max s t} A C where
  State := M.State × N.State
  stateFinite := by
    letI := M.stateFinite
    letI := N.stateFinite
    infer_instance
  initial := (M.initial, N.initial)
  step := fun (q,r) a =>
    let (q',b) := M.step q a
    let (r',c) := N.step r b
    ((q',r'),c)

theorem comp_runFrom (N : Transducer.{v,w,t} B C) (q : M.State) (r : N.State) (xs : List A) :
    (M.comp N).runFrom (q,r) xs =
      let first := M.runFrom q xs
      let second := N.runFrom r first.2
      ((first.1,second.1), second.2) := by
  induction xs generalizing q r with
  | nil => rfl
  | cons a xs ih =>
    change (let p := M.step q a; let z := N.step r p.2
      let tail := (M.comp N).runFrom (p.1,z.1) xs
      (tail.1,z.2 :: tail.2)) = _
    dsimp only
    rw [ih]
    rfl

theorem comp_output (N : Transducer.{v,w,t} B C) (xs : List A) :
    (M.comp N).output xs = N.output (M.output xs) := by
  change ((M.comp N).runFrom (M.initial,N.initial) xs).2 =
    (N.runFrom N.initial (M.runFrom M.initial xs).2).2
  rw [comp_runFrom]

theorem comp_wordOutput (N : Transducer.{v,w,t} B C) {n : ℕ} (x : Word A n) :
    (M.comp N).wordOutput x = N.wordOutput (M.wordOutput x) := by
  apply List.ofFn_inj.mp
  rw [ofFn_wordOutput, ofFn_wordOutput, ofFn_wordOutput, comp_output]

def identity (A : Type u) : Transducer.{u,u,0} A A where
  State := Unit
  stateFinite := inferInstance
  initial := ()
  step := fun _ a => ((),a)

theorem identity_runFrom (q : (identity A).State) (xs : List A) :
    (identity A).runFrom q xs = ((), xs) := by
  induction xs generalizing q with
  | nil => cases q; rfl
  | cons a xs ih =>
    change (let r := (identity A).runFrom () xs; (r.1, a :: r.2)) = ((), a :: xs)
    rw [ih]
    rfl

theorem identity_output (xs : List A) : (identity A).output xs = xs := by
  simp [output, run, identity_runFrom]

theorem identity_wordOutput {n : ℕ} (x : Word A n) : (identity A).wordOutput x = x := by
  apply List.ofFn_inj.mp
  rw [ofFn_wordOutput, identity_output]

end Transducer
end STE.Operational.Shannon
