import Ste.Operational.Entropy
import Ste.Operational.Literature.R02.Weighted
import Ste.Operational.Literature.R02.Conditioning

/-!
# Information lost by conditioning on the common label

The quotient and world formulas give the same class. For STE scopes we can
replace the common label with the observed overlap only under an explicit
hypothesis. Cycle dimension and the vanishing of a particular class are
separate conclusions.
-/

namespace STE.Operational.Shannon.Law

open STE.Observation STE.Operational.Incidence STE.PartitionRank Module

variable {Ω : Type*} [Fintype Ω] (μ : Law Ω) (P Q : Setoid Ω)

theorem log_class : (Submodule.Quotient.mk (μ.logRatio P Q) : RealH1 P Q) = μ.logClass P Q := by
  rw [logClass, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  refine ⟨Sum.elim (fun a => Real.log (μ.blockMass P a) -
    Real.log (μ.blockMass (P ⊔ Q) (commonLabel P Q (.inl a))))
    (fun b => -Real.log (μ.blockMass Q b)), ?_⟩
  funext e
  induction e using Quotient.ind with
  | _ x =>
    change -Real.log (μ.blockMass Q (Quotient.mk Q x)) -
      (Real.log (μ.blockMass P (Quotient.mk P x)) -
      Real.log (μ.blockMass (P ⊔ Q) (Quotient.mk _ x))) =
      μ.logRatio P Q (Quotient.mk _ x) - Real.log (μ.mass (P ⊓ Q) x)
    rw [μ.blockMass_mk, μ.blockMass_mk, μ.blockMass_mk, μ.logRatio_mk, μ.add_log_ratio]
    ring

theorem conditional_info_bridge :
    μ.conditionalInfo P Q = 0 ↔ Full P Q ∧ μ.logClass P Q = 0 := by
  rw [← μ.information_bridge]
  constructor <;> intro h <;> linarith [μ.entropy_slack P Q]

theorem scope_information_drop :
    μ.cond (P ⊔ Q) Q = μ.cond P Q ↔ Full P Q ∧ μ.logClass P Q = 0 := by
  rw [← sub_eq_zero, ← μ.informationDrop, mutualInformation, sub_eq_zero,
    eq_comm, μ.information_bridge]

variable {V : Type*} {A : V → Type*} (T : Set (∀ v, A v)) [Fintype T]
    (ν : Law T) (U W : Set V)

theorem scope_conditional_glue (h : obs T U ⊔ obs T W = obs T (U ∩ W)) :
    ν.cond (obs T (U ∩ W)) (obs T W) = ν.cond (obs T U) (obs T W) ↔
      PairGlues T U W ∧ ν.logClass (obs T U) (obs T W) = 0 := by
  rw [← h, ν.scope_information_drop, glue_support, and_iff_right h]

theorem scope_summary (h : obs T U ⊔ obs T W = obs T (U ∩ W)) :
    (finrank ℚ (H1 (obs T U) (obs T W)) +
      (Nat.card ↥(localSections T U) + Nat.card ↥(localSections T W)) =
      Nat.card ↥(localSections T (U ∪ W)) + blockCount (obs T U ⊔ obs T W)) ∧
    (ν.cond (obs T (U ∩ W)) (obs T W) = ν.cond (obs T U) (obs T W) ↔
      PairGlues T U W ∧ ν.logClass (obs T U) (obs T W) = 0) :=
  ⟨scope_rank_formula T U W, scope_conditional_glue T ν U W h⟩


open scoped Classical

theorem fiber_entropy_sum (x : Ω) :
    (μ.fiberLaw P x).H (fiberObserver P Q x) =
    -∑ y ∈ block P x, (μ.w y / μ.mass P x) *
      Real.log (μ.mass (P ⊓ Q) y / μ.mass P x) := by
  rw [H, Finset.sum_subtype _ (fun y => mem_block P)]
  simp only [μ.fiberMass]
  rfl

theorem fiber_entropy_const {x y : Ω} (h : P.r x y) :
    (μ.fiberLaw P x).H (fiberObserver P Q x) =
    (μ.fiberLaw P y).H (fiberObserver P Q y) := by
  have he : block P x = block P y := by
    ext z
    rw [mem_block, mem_block]
    exact ⟨P.trans' (P.symm' h), P.trans' h⟩
  rw [μ.fiber_entropy_sum, μ.fiber_entropy_sum, he, μ.mass_const P h]

noncomputable def fiberEntropy : Quotient P → ℝ :=
  Quotient.lift (fun a => (μ.fiberLaw P a).H (fiberObserver P Q a))
    (fun _ _ h => μ.fiber_entropy_const P Q h)

theorem conditional_by_blocks :
    ∑ a, μ.blockMass P a * μ.fiberEntropy P Q a = μ.conditionalMean P Q := by
  rw [blockMass, sum_push]
  rfl

theorem info_drop :
    μ.conditionalInfo P Q = μ.cond (P ⊔ Q) Q - μ.cond P Q := by
  rw [← μ.informationDrop, mutualInformation]
  linarith [μ.entropy_slack P Q]

theorem scope_info_bridge {V : Type*} {A : V → Type*}
    (T : Set (∀ v, A v)) [Fintype T] (ν : Law T) (U W : Set V) :
    PairGlues T U W ∧ ν.logClass (obs T U) (obs T W) = 0 ↔
      obs T U ⊔ obs T W = obs T (U ∩ W) ∧ ν.conditionalInfo (obs T U) (obs T W) = 0 := by
  rw [glue_support, ν.conditional_info_bridge, and_assoc]
end STE.Operational.Shannon.Law
