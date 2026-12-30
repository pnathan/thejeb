import Ste.Operational.TaskCost
import Ste.Operational.TaskIncidence

/-!
# Local additive actions and the information they require

Two controllers see separate readings and contribute rational amounts.
Their sum must equal the prescribed outcome everywhere. Full support allows
cancellation against a fixed partner. The probability law enters only when
we price a feasible pair of readings.
-/
namespace STE.Operational.TaskData

open TaskIncidence Shannon

variable {T X : Type*} (c : T → X → ℚ)

def target (t : T) (x : X) (a : ℚ) := a = c t x

def LocalSum (P : Setoid T) (Q : Setoid X) : Prop :=
  ∃ (u : T → ℚ) (v : X → ℚ), (∀ s t, P.r s t → u s = u t) ∧
    (∀ x y, Q.r x y → v x = v y) ∧ ∀ t x, c t x = u t + v x

abbrev fullTable (T X : Type*) : Set (T × X) := Set.univ

def ZeroTargetClass : Prop :=
  (Submodule.Quotient.mk (edgeStatistic (fullTable T X) (fun p => c p.val.1 p.val.2)) :
    Incidence.H1 (taskObs (fullTable T X)) (dataObs (fullTable T X))) = 0

variable [Nonempty T] [Nonempty X]

theorem zero_target_iff :
    ZeroTargetClass c ↔ ∃ (u : T → ℚ) (v : X → ℚ), ∀ t x, c t x = u t + v x := by
  rw [ZeroTargetClass, edge_class_zero_iff_rows_columns]
  constructor
  · obtain ⟨t₀⟩ := ‹Nonempty T›
    obtain ⟨x₀⟩ := ‹Nonempty X›
    rintro ⟨u,v,h⟩
    exact ⟨fun t => u ⟨t,⟨(t,x₀),trivial,rfl⟩⟩, fun x => v ⟨x,⟨(t₀,x),trivial,rfl⟩⟩,
      fun t x => h ⟨(t,x),trivial⟩⟩
  · rintro ⟨u,v,h⟩
    exact ⟨fun t => u t.val, fun x => v x.val, fun p => h p.val.1 p.val.2⟩

theorem local_sum_iff (P : Setoid T) (Q : Setoid X) :
    LocalSum c P Q ↔ ZeroTargetClass c ∧
      (∀ p, answers (joint (target c)) (cell (P.prod Q) p) = jointProfile (target c) p) := by
  unfold jointProfile
  rw [zero_target_iff, preserve_menu]
  constructor
  · rintro ⟨u,v,hu,hv,h⟩
    refine ⟨⟨u,v,h⟩, ?_⟩
    intro p q hpq
    apply Setoid.ker_def.mpr
    ext a
    change a = c p.1 p.2 ↔ a = c q.1 q.2
    rw [h, h q.1, hu _ _ hpq.1, hv _ _ hpq.2]
  · rintro ⟨⟨u,v,h⟩,he⟩
    have eq : ∀ s t x y, P.r s t → Q.r x y → c s x = c t y := by
      intro s t x y hs hx
      have hm : jointProfile (target c) (s,x) = jointProfile (target c) (t,y) :=
        Setoid.ker_def.mp (he (show (P.prod Q).r (s,x) (t,y) from ⟨hs,hx⟩))
      exact (show c s x ∈ jointProfile (target c) (t,y) from hm ▸ (show
        c s x ∈ jointProfile (target c) (s,x) from rfl))
    obtain ⟨t₀⟩ := ‹Nonempty T›
    obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨u,v,?_,?_,h⟩
    · intro s t hs
      exact add_right_cancel ((h s x₀).symm.trans ((eq s t x₀ x₀ hs (Q.refl _)).trans (h t x₀)))
    · intro x y hx
      exact add_left_cancel ((h t₀ x).symm.trans ((eq t₀ t₀ x y (P.refl _) hx).trans (h t₀ y)))

theorem local_cost_iff [Fintype T] [Fintype X] (μ : Law (T × X)) (b : ℝ) :
    (∃ P Q, LocalSum c P Q ∧ μ.H (P.prod Q) ≤ b) ↔
      ZeroTargetClass c ∧ μ.H (canonicalMenuPartition (target c)) ≤ b := by
  constructor
  · rintro ⟨P,Q,h,hb⟩
    obtain ⟨hz,hm⟩ := (local_sum_iff c P Q).mp h
    exact ⟨hz, (canonical_entropy_le (target c) μ P Q hm).trans hb⟩
  · rintro ⟨hz,hb⟩
    exact ⟨_, _, (local_sum_iff c _ _).mpr ⟨hz,canonical_preserves_menu (target c)⟩,hb⟩

def countBits (t x : Bool) : ℚ := (if t then 1 else 0) + (if x then 1 else 0)
def relabelBits (t x : Bool) : ℚ := Equiv.swap (1 : ℚ) 2 (countBits t x)

/-- Reversible recoding preserves the Shannon observation but can destroy
realizability when the action law (here addition) is fixed. -/
theorem same_information_different_outcomes :
    jointMenuPartition (target countBits) = jointMenuPartition (target relabelBits) ∧
    ZeroTargetClass countBits ∧ ¬ ZeroTargetClass relabelBits := by
  refine ⟨?_, (zero_target_iff _).mpr ⟨fun t => if t then 1 else 0,
    fun x => if x then 1 else 0,fun _ _ => rfl⟩, ?_⟩
  · apply Setoid.ext
    intro p q
    change ({countBits p.1 p.2} : Set ℚ) = {countBits q.1 q.2} ↔
      ({relabelBits p.1 p.2} : Set ℚ) = {relabelBits q.1 q.2}
    simp [relabelBits]
  · rw [zero_target_iff]
    rintro ⟨u,v,h⟩
    have a := h false false
    have b := h false true
    have d := h true false
    have e := h true true
    norm_num [relabelBits, countBits, Equiv.swap_apply_def] at a b d e
    linarith

end STE.Operational.TaskData
