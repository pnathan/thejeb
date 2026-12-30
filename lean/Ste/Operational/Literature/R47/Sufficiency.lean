import Ste.Operational.Literature.R47.BinaryValue
import Ste.Operational.WeightedExamples

/-!
# A sufficiency criterion for nested observations

The common label is already a deterministic coarsening of P. For this pair,
binary tests suffice for every finite action menu. For actual STE scopes the
observed intersection can replace the common label only under a further law.
-/
noncomputable section
namespace STE.Operational
open Finset Incidence Shannon STE.Observation
open scoped Classical
namespace Shannon.Law
variable {Ω : Type*} [Fintype Ω] (μ : Law Ω) (P Q : Setoid Ω)

/-- Every finite nonempty action family admits a common-label policy that
matches or outperforms every policy based on the first observation. -/
def finiteSufficient : Prop :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (f : A → Quotient Q → ℝ),
    ∃ s : Common P Q → A, ∀ π : Quotient P → A,
      μ.policyValue P Q f π ≤ μ.policyValue P Q f (fun a => s (commonLabel P Q (.inl a)))

theorem finiteSufficient_iff_binary :
    μ.finiteSufficient P Q ↔ μ.binarySufficient P Q := by
  constructor
  · intro h g _
    exact h Bool g
  · intro h A _ _ f
    have he := (μ.predict_eq_iff_class P Q).mpr ((μ.binarySufficient_iff_class P Q).mp h)
    have hm (c : Common P Q) : ∃ i, ∀ j, μ.commonMean P Q (f j) c ≤ μ.commonMean P Q (f i) c := by
      obtain ⟨i, _, hi⟩ := exists_max_image univ (fun k => μ.commonMean P Q (f k) c) univ_nonempty
      exact ⟨i, fun j => hi j (mem_univ j)⟩
    choose s hs using hm
    refine ⟨s, fun π => ?_⟩
    unfold policyValue
    rw [he]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (hs (commonLabel P Q (.inl a)) (π a)) (μ.block_pos P a).le

theorem finiteSufficient_iff_info :
    μ.finiteSufficient P Q ↔ μ.conditionalInfo P Q = 0 := by
  rw [μ.finiteSufficient_iff_binary, μ.binarySufficient_iff_class, μ.conditional_info_bridge]

theorem finiteSufficient_iff_class :
    μ.finiteSufficient P Q ↔ Full P Q ∧ μ.logClass P Q = 0 := by
  rw [μ.finiteSufficient_iff_binary, μ.binarySufficient_iff_class]

theorem scope_decision_bridge {V : Type*} {A : V → Type*}
    (T : Set (∀ v, A v)) [Fintype T] (ν : Law T) (U W : Set V) :
    PairGlues T U W ∧ ν.logClass (obs T U) (obs T W) = 0 ↔
      obs T U ⊔ obs T W = obs T (U ∩ W) ∧ ν.finiteSufficient (obs T U) (obs T W) := by
  rw [ν.finiteSufficient_iff_info, scope_info_bridge]

end Shannon.Law

namespace InformationExamples

theorem same_support_different_value :
    uniform.finiteSufficient (P square) (Q square) ∧
    ¬ biased.binarySufficient (P square) (Q square) :=
  ⟨(uniform.finiteSufficient_iff_info _ _).mpr uniform_square.2.1,
    fun h => biased_square ((biased.binarySufficient_iff_class _ _).mp h).2⟩

theorem zero_class_insufficient (μ : Law path) :
    μ.logClass (P path) (Q path) = 0 ∧ ¬ μ.binarySufficient (P path) (Q path) :=
  ⟨path_gap μ, fun h => (support_gap μ).ne' ((μ.finiteSufficient_iff_info _ _).mp
    ((μ.finiteSufficient_iff_binary _ _).mpr h))⟩

theorem sufficient_without_scope_gluing (μ : Law diagonal) :
    μ.finiteSufficient (P diagonal) (Q diagonal) ∧ ¬ PairGlues diagonal left right :=
  ⟨(μ.finiteSufficient_iff_info _ _).mpr (diagonal_gap μ).1, (diagonal_gap μ).2⟩

end InformationExamples
end STE.Operational
