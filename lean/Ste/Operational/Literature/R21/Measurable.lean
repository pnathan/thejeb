import Ste.Operational.Literature.R21.Action
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Arithmetic

/-! The coordinate subspace sigma algebra and measurable conditioning. -/
noncomputable section
namespace STE.Operational.R21

open Finset
open scoped Classical

namespace Law
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

/-- The finite simplex carries the sigma algebra induced by its weight coordinates. -/
instance lawMeasurableSpace : MeasurableSpace (Law X) := MeasurableSpace.comap Law.w inferInstance

theorem measurable_weights : Measurable (Law.w : Law X → X → ℝ) := comap_measurable _

theorem measurable_weight (x : X) : Measurable (fun p : Law X => p.w x) :=
  (measurable_pi_apply x).comp measurable_weights

theorem measurable_push_weight (f : X → Y) (y : Y) :
    Measurable (fun p : Law X => (p.push f).w y) := by
  change Measurable (fun p : Law X => ∑ x, if f x = y then p.w x else 0)
  apply Finset.measurable_sum
  intro x _
  by_cases h : f x = y
  · simpa [h] using measurable_weight x
  · simp [h]

theorem measurable_push (f : X → Y) : Measurable (fun p : Law X => p.push f) := by
  apply measurable_comap_iff.mpr
  exact measurable_pi_iff.mpr (measurable_push_weight f)

def positive (f : X → Y) (y : Y) : Set (Law X) := {p | 0 < (p.push f).w y}

theorem measurable_positive (f : X → Y) (y : Y) : MeasurableSet (positive f y) :=
  measurableSet_lt measurable_const (measurable_push_weight f y)

def conditional (f : X → Y) (y : Y) (p : positive f y) : Law X :=
  p.val.given f y p.property

theorem conditional_measurable (f : X → Y) (y : Y) : Measurable (conditional f y) := by
  apply measurable_comap_iff.mpr
  apply measurable_pi_iff.mpr
  intro x
  change Measurable (fun p : positive f y => (if f x = y then p.val.w x else 0) / (p.val.push f).w y)
  have hw : Measurable (fun p : positive f y => p.val.w x) := (measurable_weight x).comp measurable_subtype_coe
  have hm : Measurable (fun p : positive f y => (p.val.push f).w y) :=
    (measurable_push_weight f y).comp measurable_subtype_coe
  by_cases h : f x = y
  · simp only [h, if_true]
    exact (measurable_div (G₀ := ℝ)).comp (hw.prodMk hm)
  · simp [h]

end Law

namespace Adapted
universe u v
variable {O : Type u} [PartialOrder O] {I : FiniteStructure.{u,v} O} (Q : Adapted I)
local instance measOutcomeFintype (o : O) : Fintype (I.Outcome o) := by
  letI : Finite (I.Outcome o) := I.outcome_finite o
  exact Fintype.ofFinite _
local instance measOutcomeDecidableEq (o : O) : DecidableEq (I.Outcome o) := Classical.decEq _

def positiveEvent {a b : O} (h : a ≤ b) (y : I.Outcome b) : Set ↥(Q.laws a) :=
  {p | 0 < (p.val.push (I.project h)).w y}

theorem measurable_positiveEvent {a b : O} (h : a ≤ b) (y : I.Outcome b) :
    MeasurableSet (Q.positiveEvent h y) :=
  (Law.measurable_positive (I.project h) y).preimage measurable_subtype_coe

def conditional {a b : O} (h : a ≤ b) (y : I.Outcome b) (p : Q.positiveEvent h y) : ↥(Q.laws a) :=
  ⟨p.val.val.given (I.project h) y p.property,
    Q.condition_closed h p.val.val p.val.property y p.property⟩

theorem conditional_measurable {a b : O} (h : a ≤ b) (y : I.Outcome b) :
    Measurable (Q.conditional h y) := by
  have hbase : Measurable (fun p : Q.positiveEvent h y =>
      (⟨p.val.val, p.property⟩ : Law.positive (I.project h) y)) := by
    exact (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  have hg := (Law.conditional_measurable (I.project h) y).comp hbase
  exact hg.subtype_mk

theorem action_measurable {a b : O} (h : a ≤ b) (k : ↥(Q.laws a) → ℝ)
    (hk : Measurable k) : Measurable (Q.action h k) := by
  classical
  unfold action
  apply Finset.measurable_sum
  intro y _
  let S := Q.positiveEvent h y
  have hS : MeasurableSet S := Q.measurable_positiveEvent h y
  have hm : Measurable (fun p : ↥(Q.laws a) => (p.val.push (I.project h)).w y) :=
    (Law.measurable_push_weight (I.project h) y).comp measurable_subtype_coe
  have hp : Measurable (fun p : S => (p.val.val.push (I.project h)).w y * k (Q.conditional h y p)) :=
    (measurable_mul (M := ℝ)).comp ((hm.comp measurable_subtype_coe).prodMk
      (hk.comp (Q.conditional_measurable h y)))
  have hz : Measurable (fun _ : (Sᶜ : Set ↥(Q.laws a)) => (0 : ℝ)) := measurable_const
  exact hp.dite hz hS

end Adapted
end STE.Operational.R21
