import Ste.Operational.TaskData
import Ste.Operational.InformationCohomology
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section

namespace STE.Operational.TaskIncidence

open STE.Operational.Incidence STE.Observation Module

variable {T X : Type*} (C : Set (T × X))

/-- The realized task–data pairs retained by the evidence. -/
abbrev Carrier := {p : T × X // p ∈ C}

def taskObs : Setoid (Carrier C) := Setoid.ker (fun p : Carrier C => p.1.1)
def dataObs : Setoid (Carrier C) := Setoid.ker (fun p : Carrier C => p.1.2)

def realizedTasks : Set T := Prod.fst '' C
def realizedData : Set X := Prod.snd '' C

theorem joint_observation_eq_bot : taskObs C ⊓ dataObs C = ⊥ := by
  apply Setoid.ext
  intro p q
  constructor
  · intro h
    have ht : p.1.1 = q.1.1 := Setoid.ker_def.mp h.1
    have hx : p.1.2 = q.1.2 := Setoid.ker_def.mp h.2
    exact Subtype.ext (Prod.ext ht hx)
  · intro h
    subst q
    exact ⟨rfl, rfl⟩

/-- The joint edge classes are exactly the retained task–data pairs. -/
def edgeCarrierEquiv :
    Quotient (taskObs C ⊓ dataObs C) ≃ Carrier C := by
  apply Equiv.ofBijective
    (Quotient.lift (fun p : Carrier C => p) (by
      intro p q hpq
      apply Subtype.ext
      exact Prod.ext (Setoid.ker_def.mp hpq.1) (Setoid.ker_def.mp hpq.2)))
  constructor
  · intro p q hpq
    induction p using Quotient.ind with
    | _ p =>
      induction q using Quotient.ind with
      | _ q =>
        apply Quotient.sound
        exact ⟨(Setoid.ker_def.mpr (congrArg Prod.fst (Subtype.ext_iff.mp hpq))),
          (Setoid.ker_def.mpr (congrArg Prod.snd (Subtype.ext_iff.mp hpq)))⟩
  · intro p
    exact ⟨Quotient.mk _ p, rfl⟩

def taskClassEquiv : Quotient (taskObs C) ≃ {t : T // t ∈ realizedTasks C} := by
  apply Equiv.ofBijective
    (Quotient.lift (fun p : Carrier C => ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩) (by
      intro p q hpq
      apply Subtype.ext
      exact Setoid.ker_def.mp hpq))
  constructor
  · intro p q hpq
    induction p using Quotient.ind with
    | _ p =>
      induction q using Quotient.ind with
      | _ q =>
        apply Quotient.sound
        exact Setoid.ker_def.mpr (Subtype.ext_iff.mp hpq)
  · rintro ⟨t, ⟨p, hp, hpt⟩⟩
    subst t
    exact ⟨Quotient.mk _ ⟨p, hp⟩, rfl⟩

def dataClassEquiv : Quotient (dataObs C) ≃ {x : X // x ∈ realizedData C} := by
  apply Equiv.ofBijective
    (Quotient.lift (fun p : Carrier C => ⟨p.1.2, ⟨p.1, p.2, rfl⟩⟩) (by
      intro p q hpq
      apply Subtype.ext
      exact Setoid.ker_def.mp hpq))
  constructor
  · intro p q hpq
    induction p using Quotient.ind with
    | _ p =>
      induction q using Quotient.ind with
      | _ q =>
        apply Quotient.sound
        exact Setoid.ker_def.mpr (Subtype.ext_iff.mp hpq)
  · rintro ⟨x, ⟨p, hp, hpx⟩⟩
    subst x
    exact ⟨Quotient.mk _ ⟨p, hp⟩, rfl⟩

/-- H⁰ of the task–data incidence graph is the space of common-label statistics. -/
def taskData_H0_equiv :
    (Incidence.Common (taskObs C) (dataObs C) → ℚ) ≃ₗ[ℚ]
      Incidence.H0 (taskObs C) (dataObs C) :=
  Incidence.common_H0 (taskObs C) (dataObs C)

theorem taskData_dimension_balance [Fintype (Carrier C)] :
    finrank ℚ (Incidence.H1 (taskObs C) (dataObs C)) +
      Nat.card {t : T // t ∈ realizedTasks C} +
      Nat.card {x : X // x ∈ realizedData C} =
      Nat.card (Carrier C) +
      Nat.card (Incidence.Common (taskObs C) (dataObs C)) := by
  classical
  have h := Incidence.dimension_balance (taskObs C) (dataObs C)
  unfold STE.PartitionRank.blockCount at h
  simp only [← Nat.card_eq_fintype_card] at h
  rw [Nat.card_congr (taskClassEquiv C),
    Nat.card_congr (dataClassEquiv C),
    Nat.card_congr (edgeCarrierEquiv C)] at h
  simpa only [Nat.add_assoc] using h

/-- Edge statistic induced by a scalar function on the retained support. -/
def edgeStatistic (c : Carrier C → ℚ) :
    Incidence.Edge (taskObs C) (dataObs C) → ℚ :=
  c ∘ edgeCarrierEquiv C

@[simp] theorem edgeCarrierEquiv_mk (p : Carrier C) :
    edgeCarrierEquiv C (Quotient.mk (taskObs C ⊓ dataObs C) p) = p := rfl

@[simp] theorem taskClassEquiv_mk (p : Carrier C) :
    taskClassEquiv C (Quotient.mk (taskObs C) p) =
      ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩ := rfl

@[simp] theorem dataClassEquiv_mk (p : Carrier C) :
    dataClassEquiv C (Quotient.mk (dataObs C) p) =
      ⟨p.1.2, ⟨p.1, p.2, rfl⟩⟩ := rfl

def rowColumnOnSupport (c : Carrier C → ℚ) : Prop :=
  ∃ u : {t : T // t ∈ realizedTasks C} → ℚ,
    ∃ v : {x : X // x ∈ realizedData C} → ℚ,
      ∀ p : Carrier C, c p = u ⟨p.1.1, Set.mem_image_of_mem Prod.fst p.2⟩ +
        v ⟨p.1.2, Set.mem_image_of_mem Prod.snd p.2⟩

theorem edge_class_zero_iff_rows_columns (c : Carrier C → ℚ) :
    (Submodule.Quotient.mk (edgeStatistic C c) :
      Incidence.H1 (taskObs C) (dataObs C)) = 0 ↔ rowColumnOnSupport C c := by
  constructor
  · intro hz
    have hadd := (Incidence.class_eq_iff (taskObs C) (dataObs C)
      (edgeStatistic C c) 0).mp (by simpa using hz)
    obtain ⟨u, v, huv⟩ := hadd
    refine ⟨fun t => u ((taskClassEquiv C).symm t),
      fun x => v ((dataClassEquiv C).symm x), ?_⟩
    intro p
    have hp := huv p
    have ht : (taskClassEquiv C).symm ⟨p.1.1, Set.mem_image_of_mem Prod.fst p.2⟩ =
        Quotient.mk (taskObs C) p := by
      apply (taskClassEquiv C).injective
      simp
    have hx : (dataClassEquiv C).symm ⟨p.1.2, Set.mem_image_of_mem Prod.snd p.2⟩ =
        Quotient.mk (dataObs C) p := by
      apply (dataClassEquiv C).injective
      simp
    have huEq := congrArg u ht
    have hvEq := congrArg v hx
    calc
      c p = u (Quotient.mk (taskObs C) p) + v (Quotient.mk (dataObs C) p) := by
        simpa [edgeStatistic] using hp
      _ = u ((taskClassEquiv C).symm ⟨p.1.1, Set.mem_image_of_mem Prod.fst p.2⟩) +
          v ((dataClassEquiv C).symm ⟨p.1.2, Set.mem_image_of_mem Prod.snd p.2⟩) := by
        rw [← huEq, ← hvEq]
  · rintro ⟨u, v, huv⟩
    have hadd : Incidence.AdditiveOnSupport (taskObs C) (dataObs C)
        (edgeStatistic C c - 0) := by
      refine ⟨u ∘ taskClassEquiv C, v ∘ dataClassEquiv C, ?_⟩
      intro p
      simpa [edgeStatistic] using huv p
    have hclass := (Incidence.class_eq_iff (taskObs C) (dataObs C)
      (edgeStatistic C c) 0).mpr hadd
    simpa using hclass

end STE.Operational.TaskIncidence
