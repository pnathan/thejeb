import Ste.Operational.Graph
import Ste.Operational.Incidence
import Ste.Operational.ObservationSections
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# The incidence cohomology of two observations

An edge is an occupied joint block. Repeating a world in the same joint block
does not create an extra edge. The differential uses constant coefficients
and the orientation from the first observation to the second.
-/

noncomputable section

namespace STE.Operational.Incidence

open STE.PartitionRank STE.Observation Module
open scoped Classical

variable {X : Type*} (P Q : Setoid X)

def graph : graph_data (Vertex P Q) (Edge P Q) := ⟨src P Q, dst P Q⟩

/-- Equality of common labels is exactly reachability in the incidence graph.
The converse uses the universal property with a path predicate as statistic. -/
theorem commonLabel_eq_iff_path (u v : Vertex P Q) :
    commonLabel P Q u = commonLabel P Q v ↔
      Relation.EqvGen (graph P Q).adjacent u v := by
  constructor
  · intro h
    let reachable := Relation.EqvGen (graph P Q).adjacent u
    have ha : Agrees P Q reachable := by
      intro e
      have step : Relation.EqvGen (graph P Q).adjacent (src P Q e) (dst P Q e) :=
        .rel _ _ ⟨e, Or.inl ⟨rfl, rfl⟩⟩
      exact propext ⟨fun hu => .trans _ _ _ hu step,
        fun hv => .trans _ _ _ hv (.symm _ _ step)⟩
    obtain ⟨g, hg, _⟩ := (common_universal P Q reachable).mp ha
    have eq : reachable u = reachable v := by rw [hg, Function.comp_apply, Function.comp_apply, h]
    exact eq.mp (.refl u)
  · exact (graph P Q).agree_paths (f := commonLabel P Q) (label_agrees P Q)

abbrev incidence_d : (Vertex P Q → ℚ) →ₗ[ℚ] (Edge P Q → ℚ) :=
  (graph P Q).diffLinear

abbrev H0 := LinearMap.ker (incidence_d P Q)
abbrev H1 := (Edge P Q → ℚ) ⧸ LinearMap.range (incidence_d P Q)

/-- A statistic of the common label gives consistent readings on both sides. -/
def pull_label : (Common P Q → ℚ) →ₗ[ℚ] ↥(H0 P Q) where
  toFun g := ⟨g ∘ commonLabel P Q, ((graph P Q).diff_zero_iff _).mpr
    (fun e => congrArg g (label_agrees P Q e))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_label_inj : Function.Injective (pull_label P Q) := by
  intro f g h
  funext c
  obtain ⟨⟨a, rfl⟩, _⟩ := label_onto P Q c
  exact congrFun (congrArg Subtype.val h) (Sum.inl a)

theorem pull_label_surj : Function.Surjective (pull_label P Q) := by
  intro f
  have h : Agrees P Q f.val := ((graph P Q).diff_zero_iff _).mp f.property
  obtain ⟨g, hg, _⟩ := (common_universal P Q f.val).mp h
  exact ⟨g, Subtype.ext hg.symm⟩

def common_H0 : (Common P Q → ℚ) ≃ₗ[ℚ] ↥(H0 P Q) :=
  LinearEquiv.ofBijective _ ⟨pull_label_inj P Q, pull_label_surj P Q⟩

/-- A statistic is additive when it splits on all occupied cells. -/
def AdditiveOnSupport (z : Edge P Q → ℚ) : Prop :=
  ∃ (u : Quotient P → ℚ) (v : Quotient Q → ℚ), ∀ x : X,
    z (Quotient.mk (P ⊓ Q) x) = u (Quotient.mk P x) + v (Quotient.mk Q x)

theorem boundary_additive (f : Vertex P Q → ℚ) :
    AdditiveOnSupport P Q (incidence_d P Q f) := by
  refine ⟨fun a => -f (.inl a), fun b => f (.inr b), fun x => ?_⟩
  exact sub_eq_neg_add _ _

theorem additive_boundary {z : Edge P Q → ℚ} (h : AdditiveOnSupport P Q z) :
    z ∈ LinearMap.range (incidence_d P Q) := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨Sum.elim (fun a => -u a) v, ?_⟩
  funext e
  induction e using Quotient.inductionOn with
  | _ x =>
    rw [huv]
    change v _ - -u _ = _
    rw [sub_neg_eq_add, add_comm]

theorem class_eq_iff (z w : Edge P Q → ℚ) :
    (Submodule.Quotient.mk z : H1 P Q) = Submodule.Quotient.mk w ↔
      AdditiveOnSupport P Q (z - w) := by
  rw [Submodule.Quotient.eq]
  exact ⟨fun ⟨f, hf⟩ => hf ▸ boundary_additive P Q f, additive_boundary P Q⟩

section Finite
variable [Fintype X]

theorem kernel_dim : finrank ℚ ↥(H0 P Q) = blockCount (P ⊔ Q) := by
  rw [← (common_H0 P Q).finrank_eq, finrank_pi]
  rfl

theorem image_dim : finrank ℚ (LinearMap.range (incidence_d P Q)) + blockCount (P ⊔ Q) =
    blockCount P + blockCount Q := by
  rw [← kernel_dim, H0, LinearMap.finrank_range_add_finrank_ker, finrank_pi]
  exact Fintype.card_sum

theorem cokernel_dim : finrank ℚ (H1 P Q) + finrank ℚ (LinearMap.range (incidence_d P Q)) =
    blockCount (P ⊓ Q) := by
  exact ((LinearMap.range (incidence_d P Q)).finrank_quotient_add_finrank).trans (finrank_pi ℚ)

theorem dimension_balance :
    finrank ℚ (H1 P Q) + (blockCount P + blockCount Q) =
      blockCount (P ⊓ Q) + blockCount (P ⊔ Q) := by
  rw [← image_dim, ← add_assoc, cokernel_dim]

/-- The defect in submodularity of the merge count is exactly the first Betti number. -/
theorem H1_rankSlack : finrank ℚ (H1 P Q) = rankSlack P Q := by
  rw [rankSlack_eq_blockCount, ← dimension_balance, Nat.add_sub_cancel]

theorem joint_distance_H1 :
    shannonDist P (P ⊓ Q) + shannonDist (P ⊓ Q) Q =
      shannonDist P Q + 2 * finrank ℚ (H1 P Q) := by
  rw [H1_rankSlack, joint_detour]

end Finite

variable {V : Type*} {A : V → Type*} (T : Set (∀ v, A v)) (U W : Set V)

def scope_H1 : (↥(localSections T (U ∪ W)) → ℚ) ≃ₗ[ℚ]
    (Edge (obs T U) (obs T W) → ℚ) :=
  LinearEquiv.funCongrLeft ℚ ℚ (joint_sections T U W)

theorem joint_restrict (e : Edge (obs T U) (obs T W)) :
    src _ _ e = .inl ((observationEquiv T U).symm
      (sectionRestrict Set.subset_union_left (joint_sections T U W e))) ∧
    dst _ _ e = .inr ((observationEquiv T W).symm
      (sectionRestrict Set.subset_union_right (joint_sections T U W e))) := by
  induction e using Quotient.inductionOn with
  | _ x =>
    constructor
    · exact congrArg Sum.inl ((observationEquiv T U).symm_apply_apply (Quotient.mk _ x)).symm
    · exact congrArg Sum.inr ((observationEquiv T W).symm_apply_apply (Quotient.mk _ x)).symm

theorem scope_rank_formula [Fintype T] :
    finrank ℚ (H1 (obs T U) (obs T W)) +
      (Nat.card ↥(localSections T U) + Nat.card ↥(localSections T W)) =
      Nat.card ↥(localSections T (U ∪ W)) + blockCount (obs T U ⊔ obs T W) := by
  rw [← Nat.card_congr (observationEquiv T U), ← Nat.card_congr (observationEquiv T W),
    ← Nat.card_congr (joint_sections T U W), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact dimension_balance _ _

end STE.Operational.Incidence
