import Ste.Operational.TaskProduct
import Ste.Operational.Literature.R02.Metric

/-!
# Entropy cost of separate menu observations

With a positive law on the full task–data product, the coarsest preserving
pair attains the least entropy among separate observations. The excess over
the joint menu entropy is the uncertainty of the separate observation after
the joint menu is known.
-/

namespace STE.Operational.TaskData

open STE.Operational.Shannon

variable {T X A : Type*} (R : T → X → A → Prop)

/-- The coarsest joint observation that preserves the menu. -/
def jointMenuPartition : Setoid (T × X) :=
  Setoid.ker (jointProfile R)

/-- The canonical observation by separate full task and data profiles. -/
def canonicalMenuPartition : Setoid (T × X) :=
  (tasksOn R Set.univ).prod (dataFor R Set.univ)

theorem canonical_preserves_menu (p : T × X) :
    answers (joint R) (cell (canonicalMenuPartition R) p) = jointProfile R p :=
  (preserve_product_menu R _ _).mpr ⟨le_rfl, le_rfl⟩ p

theorem canonical_refines_joint :
    canonicalMenuPartition R ≤ jointMenuPartition R :=
  (preserve_menu R (canonicalMenuPartition R)).mp (canonical_preserves_menu R)

variable [Fintype T] [Fintype X] (μ : Law (T × X))

theorem canonical_entropy_le (P : Setoid T) (Q : Setoid X)
    (h : ∀ p, answers (joint R) (cell (P.prod Q) p) = jointProfile R p) :
    μ.H (canonicalMenuPartition R) ≤ μ.H (P.prod Q) := by
  obtain ⟨hP, hQ⟩ := (preserve_product_menu R P Q).mp h
  exact μ.H_antitone (prod_mono hP hQ)

/-- The minimum entropy is attained by the canonical pair. -/
theorem menu_entropy_minimum :
    IsLeast {c : ℝ | ∃ (P : Setoid T) (Q : Setoid X),
      (∀ p, answers (joint R) (cell (P.prod Q) p) = jointProfile R p) ∧
      c = μ.H (P.prod Q)} (μ.H (canonicalMenuPartition R)) := by
  refine ⟨⟨tasksOn R Set.univ, dataFor R Set.univ, canonical_preserves_menu R, rfl⟩, ?_⟩
  rintro c ⟨P, Q, h, rfl⟩
  exact canonical_entropy_le R μ P Q h

theorem joint_entropy_lower_bound :
    μ.H (jointMenuPartition R) ≤ μ.H (canonicalMenuPartition R) :=
  μ.H_antitone (canonical_refines_joint R)

theorem menu_entropy_gap_cond :
    μ.H (canonicalMenuPartition R) - μ.H (jointMenuPartition R) =
      μ.cond (jointMenuPartition R) (canonicalMenuPartition R) := by
  have h := μ.chain_rule (jointMenuPartition R) (canonicalMenuPartition R)
  rw [inf_eq_right.mpr (canonical_refines_joint R)] at h
  linarith

theorem menu_entropy_gap_rho :
    μ.H (canonicalMenuPartition R) - μ.H (jointMenuPartition R) =
      μ.rho (canonicalMenuPartition R) (jointMenuPartition R) := by
  rw [menu_entropy_gap_cond, Law.rho,
    (μ.cond_zero_iff _ _).mpr (canonical_refines_joint R), zero_add]

theorem menu_entropy_eq_iff :
    μ.H (canonicalMenuPartition R) = μ.H (jointMenuPartition R) ↔
      canonicalMenuPartition R = jointMenuPartition R := by
  rw [← sub_eq_zero, menu_entropy_gap_rho, Law.rho_zero]

end STE.Operational.TaskData
