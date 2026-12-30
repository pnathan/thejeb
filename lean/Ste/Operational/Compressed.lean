import Ste.Operational.TaskSupport
import Ste.Operational.TaskIncidence

/-!
# Additive actions on compressed readings

The worlds may themselves be a subtype of supported task–datum pairs.
An edge is an occupied pair of messages. There is no completion of the
support to a rectangle. Labels on absent cells play no role.
-/
noncomputable section
namespace STE.Operational.Compressed
open Incidence

variable {W A : Type*} (P Q : Setoid W)

/-- OD.52. A target is defined on the message graph exactly when its value
is determined by the joint reading. The lift on occupied edges is unique. -/
theorem descend_target (c : W → A) :
    P ⊓ Q ≤ Setoid.ker c ↔
    ∃! z : Edge P Q → A, ∀ w, z (Quotient.mk (P ⊓ Q) w) = c w := by
  constructor
  · intro h
    refine ⟨Quotient.lift c (fun _ _ e => h e), fun _ => rfl, ?_⟩
    intro z hz
    funext e
    induction e using Quotient.ind with
    | _ w => exact hz w
  · rintro ⟨z, hz, _⟩ w w' h
    exact (hz w).symm.trans ((congrArg z (Quotient.sound h)).trans (hz w'))

/-- Two local controllers may use only their own message. -/
def Implements (c : W → ℚ) : Prop :=
  ∃ (u : Quotient P → ℚ) (v : Quotient Q → ℚ),
    ∀ w, c w = u (Quotient.mk P w) + v (Quotient.mk Q w)

def desc (c : W → ℚ) (h : P ⊓ Q ≤ Setoid.ker c) : Edge P Q → ℚ :=
  Quotient.lift c (fun _ _ e => h e)

def obstruction (c : W → ℚ) (h : P ⊓ Q ≤ Setoid.ker c) : H1 P Q :=
  Submodule.Quotient.mk (desc P Q c h)

/-- OD.53. After descent the entire remaining obstruction is a class in H¹. -/
theorem quotient_actions (c : W → ℚ) (h : P ⊓ Q ≤ Setoid.ker c) :
    Implements P Q c ↔ obstruction P Q c h = 0 := by
  have hz := class_eq_iff P Q (desc P Q c h) 0
  simp only [sub_zero, Submodule.Quotient.mk_zero] at hz
  exact hz.symm

theorem implementation_test (c : W → ℚ) :
    Implements P Q c ↔ ∃ h : P ⊓ Q ≤ Setoid.ker c, obstruction P Q c h = 0 := by
  constructor
  · intro hi
    have hf : P ⊓ Q ≤ Setoid.ker c := by
      obtain ⟨u, v, huv⟩ := hi
      intro w w' e
      apply Setoid.ker_def.mpr
      rw [huv w, huv w', Quotient.sound e.1, Quotient.sound e.2]
    exact ⟨hf, (quotient_actions P Q c hf).mp hi⟩
  · rintro ⟨h, hz⟩
    exact (quotient_actions P Q c h).mpr hz

/-- On feasible pairs these are precisely the two separate readings
whose joint observation is TaskData.supported. -/
theorem supported_test {T X : Type*} (C : Set (T × X)) (U : Setoid T) (V : Setoid X)
    (c : C → ℚ) :
    let L := Setoid.comap (fun p : C => p.val.1) U
    let R := Setoid.comap (fun p : C => p.val.2) V
    Implements L R c ↔ ∃ h : TaskData.supported C U V ≤ Setoid.ker c,
      obstruction L R c h = 0 :=
  implementation_test _ _ _

namespace Path

/-- The two occurrences of the true row are initially separate.
The false row is shared, so the four edges form a path. -/
def splitRow : Setoid (Bool × Bool) :=
  Setoid.ker fun w => (w.1, w.1 && w.2)
def row : Setoid (Bool × Bool) := Setoid.ker Prod.fst
def col : Setoid (Bool × Bool) := Setoid.ker Prod.snd
def price (w : Bool × Bool) : ℚ := if w.1 && w.2 then 1 else 0

theorem merge : splitRow < row := by
  refine lt_of_le_not_ge ?_ ?_
  · intro x y e
    have h : (x.1, x.1 && x.2) = (y.1, y.1 && y.2) := e
    exact Prod.mk.inj h |>.1
  intro h
  have bad := h (show row.r (true,false) (true,true) from rfl)
  exact Bool.false_ne_true (congrArg Prod.snd (Setoid.ker_def.mp bad))

theorem joint_full : row ⊓ col = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro x y e
  exact Prod.ext (Setoid.ker_def.mp e.1) (Setoid.ker_def.mp e.2)

theorem same_joint : splitRow ⊓ col = row ⊓ col :=
  le_antisymm (inf_le_inf_right _ merge.le) (joint_full ▸ bot_le)

theorem path_solution : Implements splitRow col price := by
  have hf : ∀ x y, splitRow.r x y → price x = price y := by
    intro x y h
    have e : (x.1 && x.2) = (y.1 && y.2) := congrArg Prod.snd (Setoid.ker_def.mp h)
    simp only [price, e]
  exact ⟨Quotient.lift price hf, fun _ => 0, fun _ => (add_zero _).symm⟩

theorem square_failure : ¬ Implements row col price := by
  rintro ⟨u, v, eq⟩
  have e (a b : Bool) :
      (if a && b then (1 : ℚ) else 0) =
        u (Quotient.mk row (a,false)) + v (Quotient.mk col (false,b)) := by
    have ha : Quotient.mk row (a,b) = Quotient.mk row (a,false) := Quotient.sound rfl
    have hb : Quotient.mk col (a,b) = Quotient.mk col (false,b) := Quotient.sound rfl
    rw [← ha, ← hb]
    exact eq (a,b)
  have h₀ := e false false
  have h₁ := e false true
  have h₂ := e true false
  have h₃ := e true true
  norm_num at h₀ h₁ h₂ h₃
  linarith

/-- OD.55. The joint partition stays identical, but an endpoint merge
creates an obstructed square. In particular the target still descends. -/
theorem cycle_control :
    splitRow < row ∧ splitRow ⊓ col = row ⊓ col ∧
    (∃ h : splitRow ⊓ col ≤ Setoid.ker price, obstruction splitRow col price h = 0) ∧
    (∃ h : row ⊓ col ≤ Setoid.ker price, obstruction row col price h ≠ 0) := by
  have h : row ⊓ col ≤ Setoid.ker price := by rw [joint_full]; exact bot_le
  exact ⟨merge, same_joint, (implementation_test _ _ _).mp path_solution, h,
    fun hz => square_failure ((quotient_actions _ _ _ h).mpr hz)⟩

end Path
end STE.Operational.Compressed
