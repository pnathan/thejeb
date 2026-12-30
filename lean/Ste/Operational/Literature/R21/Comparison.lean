import Ste.Operational.Literature.R21.ComplexTest
import Ste.Operational.Literature.R47.Sufficiency

/-!
# A comparison through evaluation on a law (V.41)

On the full simplex of Shannon readings, a degree-one class can be evaluated
on each reading under a specified law. A lattice square then gives a scalar.
The distinguished entropy class need not vanish when that scalar does.
-/
noncomputable section
namespace STE.Operational.R21
open scoped Classical

local instance comparisonFintype {O : Type*} [PartialOrder O] {I : FiniteStructure O} (a : O) :
    Fintype (I.Outcome a) := by
  letI : Finite (I.Outcome a) := I.outcome_finite a
  exact Fintype.ofFinite _

namespace Adapted
universe u v
variable {O : Type u} [PartialOrder O] {I : FiniteStructure.{u,v} O} (Q : Adapted I)

/-- Evaluation is well defined because degree-one boundaries vanish at α=1. -/
def classEval (a : O) (p : ↥(Q.laws a)) : Q.FirstCohomology → ℝ :=
  Quotient.lift (fun z : Q.Cocycle1 => z.val.eval (le_refl a) p)
    (fun z w e => (Q.boundaryEquivalent_iff z w).mp e (le_refl a) p)

theorem classEval_entropy (a : O) (p : ↥(Q.laws a)) :
    Q.classEval a p Q.entropyClass = p.val.entropy :=
  Q.entropyObserve_self a p
end Adapted

namespace Comparison
open Incidence
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

abbrev family (Ω : Type*) [Fintype Ω] [Nonempty Ω] := fullSimplex (shannonStructure Ω)

def evaluate (μ : Shannon.Law Ω) (P : Setoid Ω) : (family Ω).FirstCohomology → ℝ :=
  (family Ω).classEval P ⟨(Law.ofShannon μ).push (Quotient.mk P), trivial⟩

theorem evaluate_entropy (μ : Shannon.Law Ω) (P : Setoid Ω) :
    evaluate μ P (family Ω).entropyClass = μ.H P := by
  unfold evaluate
  rw [Adapted.classEval_entropy]
  have hk : Setoid.ker (Quotient.mk P) = P :=
    Setoid.ext fun _ _ => ⟨Quotient.exact, Quotient.sound⟩
  letI : Fintype (Quotient P) := comparisonFintype (I := shannonStructure Ω) P
  letI : DecidableEq (Quotient P) := Classical.decEq _
  exact (Law.entropy_push_ofShannon μ (Quotient.mk P)).trans (congrArg μ.H hk)

def defect (μ : Shannon.Law Ω) (P Q : Setoid Ω) (z : (family Ω).FirstCohomology) : ℝ :=
  evaluate μ P z + evaluate μ Q z - (evaluate μ (P ⊓ Q) z + evaluate μ (P ⊔ Q) z)

theorem defect_entropy (μ : Shannon.Law Ω) (P Q : Setoid Ω) :
    defect μ P Q (family Ω).entropyClass = μ.conditionalInfo P Q := by
  simp only [defect, evaluate_entropy, μ.entropy_slack P Q, add_sub_cancel_left]

theorem defect_zero_iff_class (μ : Shannon.Law Ω) (P Q : Setoid Ω) :
    defect μ P Q (family Ω).entropyClass = 0 ↔ Full P Q ∧ μ.logClass P Q = 0 := by
  rw [defect_entropy, μ.conditional_info_bridge]

theorem defect_zero_iff_sufficient (μ : Shannon.Law Ω) (P Q : Setoid Ω) :
    defect μ P Q (family Ω).entropyClass = 0 ↔ μ.finiteSufficient P Q := by
  rw [defect_entropy, μ.finiteSufficient_iff_info]

open InformationExamples
local instance : Nonempty square := ⟨sq0⟩

theorem square_entropy_ne_zero : (family square).entropyClass ≠ 0 := by
  apply Adapted.full_simplex_entropy_class_nonzero (P square)
  change Nat.card (Quotient (P square)) = 2
  rw [Nat.card_eq_fintype_card]
  exact square_counts.1

/-- A fixed class has different lattice defects on two laws on the same square. -/
theorem square_test :
    (family square).entropyClass ≠ 0 ∧
    defect uniform (P square) (Q square) (family square).entropyClass = 0 ∧
    0 < defect biased (P square) (Q square) (family square).entropyClass := by
  rw [defect_entropy, defect_entropy]
  exact ⟨square_entropy_ne_zero, uniform_square.2.1, biased_info⟩

/-- No law-independent function can send the same entropy class to the
respective log-mass classes of all strictly positive laws. -/
theorem no_fixed_comparison :
    ¬ ∃ F : (family square).FirstCohomology → Shannon.Law.RealH1 (P square) (Q square),
      ∀ μ : Shannon.Law square, F (family square).entropyClass =
        μ.logClass (P square) (Q square) := by
  rintro ⟨F, h⟩
  exact biased_square ((h biased).symm.trans ((h uniform).trans uniform_square.1))

end Comparison
end STE.Operational.R21
