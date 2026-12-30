import Ste.Operational.Noise
import Ste.Operational.InformationExamples
import Ste.Operational.InformationPullback

/-! One failed predicate fills the missing cell of the binary square. -/
noncomputable section
namespace STE.Operational.NoiseExample
open STE.Operational.Noise STE.Operational.InformationExamples
open STE.Operational.Incidence STE.Operational.ObservationMaps
open STE.Operational.InformationPullback STE.Observation
open scoped Classical

def evidence (_ : Fin 1) (x : World) : Prop := x ≠ three

theorem cost_evidence (x : World) : cost evidence x = if x = three then 1 else 0 := by
  by_cases h : x = three
  · subst x
    have hf : failures evidence three = Finset.univ := by
      ext i
      simp [failures, evidence]
    simp [cost, hf]
  · have hf : failures evidence x = ∅ := by
      ext i
      simp [failures, evidence, h]
    simp [cost, hf, h]

theorem world_cases (x : World) : x = zero ∨ x = one ∨ x = two ∨ x = three := by
  cases h0 : x 0 <;> cases h1 : x 1
  · left; funext i; fin_cases i <;> simp [zero, h0,h1]
  · right; left; funext i; fin_cases i <;> simp [one, h0,h1]
  · right; right; left; funext i; fin_cases i <;> simp [two, h0,h1]
  · right; right; right; funext i; fin_cases i <;> simp [three, h0,h1]

theorem one_ne_three : one ≠ three := by
  intro h
  have := congrFun h 0
  simp [one, three] at this

theorem two_ne_three : two ≠ three := by
  intro h
  have := congrFun h 1
  simp [two, three] at this

theorem one_predicate : feasible evidence 0 = path ∧ feasible evidence 1 = square := by
  constructor
  · ext x
    simp only [feasible, cost_evidence]
    rcases world_cases x with rfl | rfl | rfl | rfl <;>
      simp [path, zero_ne_three, one_ne_three, two_ne_three, Ne.symm zero_ne_three, Ne.symm one_ne_three, Ne.symm two_ne_three]
  · ext x
    simp only [feasible, cost_evidence, square, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    split <;> omega

theorem inclusion : feasible evidence 0 ⊆ feasible evidence 1 := noise_mono evidence (by omega)

def noiseMap : ObserverMap (obs (feasible evidence 0) left) (obs (feasible evidence 0) right)
    (obs (feasible evidence 1) left) (obs (feasible evidence 1) right) :=
  ObserverMap.include_worlds inclusion left right

def indicatorAt (T : Set World) (h : T = square) : Edge (obs T left) (obs T right) → ℚ := by
  subst T
  exact indicator

theorem indicatorAt_nonzero (T : Set World) (h : T = square) :
    (Submodule.Quotient.mk (indicatorAt T h) : H1 (obs T left) (obs T right)) ≠ 0 := by
  subst T
  exact square_class

def noiseIndicator := indicatorAt (feasible evidence 1) one_predicate.2

theorem noise_indicator_nonzero :
    (Submodule.Quotient.mk noiseIndicator : H1 (obs (feasible evidence 1) left)
      (obs (feasible evidence 1) right)) ≠ 0 :=
  indicatorAt_nonzero _ _

theorem noise_indicator_dies :
    pull_H1 noiseMap (Submodule.Quotient.mk noiseIndicator) = 0 := by
  have hdim : Module.finrank ℚ (H1 (obs (feasible evidence 0) left)
      (obs (feasible evidence 0) right)) = 0 := by
    rw [one_predicate.1]
    exact path_H1
  letI := (Module.finrank_zero_iff).mp hdim
  exact Subsingleton.elim _ _

theorem noise_class_dies :
    ∃ c : H1 (obs (feasible evidence 1) left) (obs (feasible evidence 1) right),
      c ≠ 0 ∧ pull_H1 noiseMap c = 0 :=
  ⟨Submodule.Quotient.mk noiseIndicator, noise_indicator_nonzero, noise_indicator_dies⟩

theorem stable_query (r : ℕ) :
    (∃ f : (left → Bool) → Bool, ∀ x ∈ feasible evidence r, f (left.restrict x) = x 0) ∧
    ¬ ∃ b : Bool, ∀ x ∈ feasible evidence r, x 0 = b := by
  constructor
  · exact ⟨fun s => s ⟨0, by simp [left]⟩, fun _ _ => rfl⟩
  · intro h
    obtain ⟨b,hb⟩ := h
    have hz : zero ∈ feasible evidence r := by
      apply (noise_mono evidence (Nat.zero_le r))
      rw [one_predicate.1]
      simp [path]
    have ht : two ∈ feasible evidence r := by
      apply (noise_mono evidence (Nat.zero_le r))
      rw [one_predicate.1]
      simp [path]
    have h0 := hb zero hz
    have h1 := hb two ht
    simp [zero] at h0
    simp [two] at h1
    exact Bool.false_ne_true (h0.symm.trans h1)

end STE.Operational.NoiseExample
