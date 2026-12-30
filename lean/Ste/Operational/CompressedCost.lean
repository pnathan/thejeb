import Ste.Operational.Compressed
import Ste.Operational.Literature.R02.Entropy
import Ste.Operational.Literature.R39.Checks
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Minimum observation cost on a finite support

The realizable joint readings form a finite set even when the message
alphabets or the policy action space are infinite. Costs are in nats.
-/
noncomputable section
namespace STE.Operational
open Shannon
variable {W : Type*} [Fintype W] (μ : Law W)

theorem partition_minimum (S : Set (Setoid W)) (hs : S.Nonempty) :
    ∃ P ∈ S, ∀ Q ∈ S, μ.H P ≤ μ.H Q := by
  letI : Finite (Setoid W) :=
    Finite.of_injective (fun P : Setoid W => P.r)
      (fun _ _ h => Setoid.ext fun a b => iff_of_eq (congrFun (congrFun h a) b))
  exact Set.exists_min_image S μ.H (Set.toFinite _) hs

namespace Compressed

/-- OD.54. Restrict pairs to any admissible sensor family. This includes
all pairs induced by task and datum partitions on a finite support.
The equivalence rules out an optimum when no pair implements the target. -/
theorem finite_optimum (allowed : Setoid W → Setoid W → Prop) (c : W → ℚ) :
    (∃ P Q, allowed P Q ∧ Implements P Q c) ↔
      ∃ P Q, allowed P Q ∧ Implements P Q c ∧
        ∀ P' Q', allowed P' Q' → Implements P' Q' c → μ.H (P ⊓ Q) ≤ μ.H (P' ⊓ Q') := by
  let S : Set (Setoid W) := {J | ∃ P Q, allowed P Q ∧ Implements P Q c ∧ J = P ⊓ Q}
  constructor
  · rintro ⟨P, Q, ha, hi⟩
    obtain ⟨J, ⟨L, R, hl, hr, rfl⟩, hmin⟩ :=
      partition_minimum μ S ⟨_, P, Q, ha, hi, rfl⟩
    exact ⟨L, R, hl, hr, fun P' Q' h h' => hmin _ ⟨P', Q', h, h', rfl⟩⟩
  · rintro ⟨P, Q, ha, hi, _⟩
    exact ⟨P, Q, ha, hi⟩

theorem Path.same_entropy (p : Law (Bool × Bool)) :
    p.H (Path.splitRow ⊓ Path.col) = p.H (Path.row ⊓ Path.col) :=
  congrArg p.H Path.same_joint

end Compressed

namespace R39

variable {A B : Type*} (R : W → A → Prop) (s : W → B)

/-- For each policy, the extra cost of its reading is its conditional
entropy given the statistic that must be preserved. -/
theorem policy_gap (f : W → A) :
    μ.H (Setoid.ker (fun w => (s w, f w))) - μ.H (Setoid.ker s) =
      μ.cond (Setoid.ker s) (Setoid.ker f) := by
  have h : Setoid.ker (fun w => (s w, f w)) = Setoid.ker s ⊓ Setoid.ker f := by
    apply Setoid.ext
    intro x y
    exact Prod.mk.injEq _ _ _ _ |>.to_iff
  rw [h, μ.chain_rule]
  ring

/-- Sharp extra budget for a single decoder with unrestricted readings. -/
theorem incremental_budget (b : ℝ) :
    (∃ P : Setoid W, P ≤ Setoid.ker s ∧ Sufficient R P ∧ μ.H P - μ.H (Setoid.ker s) ≤ b) ↔
    ∃ f : W → A, (∀ w, R w (f w)) ∧ μ.cond (Setoid.ker s) (Setoid.ker f) ≤ b := by
  simp_rw [← policy_gap μ s, sub_le_iff_le_add]
  exact joint_budget R s μ.H μ.H_antitone _

/-- A minimum is attained as long as each world has a valid action.
No finiteness assumption on the action space is needed. -/
theorem incremental_minimum (h : ∀ w, ∃ a, R w a) :
    ∃ f : W → A, (∀ w, R w (f w)) ∧
      IsLeast {d : ℝ | ∃ P : Setoid W, P ≤ Setoid.ker s ∧ Sufficient R P ∧
        d = μ.H P - μ.H (Setoid.ker s)} (μ.cond (Setoid.ker s) (Setoid.ker f)) := by
  let S : Set (Setoid W) := {P | P ≤ Setoid.ker s ∧ Sufficient R P}
  choose g hg using h
  have hs : S.Nonempty := ⟨⊥, bot_le, policy_implies_sufficient hg bot_le⟩
  obtain ⟨P, hp, hm⟩ := partition_minimum μ S hs
  obtain ⟨f, hf, he⟩ := (joint_policy R s P).mp hp
  let J := Setoid.ker (fun w => (s w, f w))
  have hj : J ∈ S := (joint_policy R s J).mpr ⟨f, hf, le_rfl⟩
  refine ⟨f, hf, ⟨J, hj.1, hj.2, (policy_gap μ s f).symm⟩, ?_⟩
  rintro _ ⟨Q, hq, hq', rfl⟩
  rw [← policy_gap μ s f]
  exact sub_le_sub ((μ.H_antitone he).trans (hm Q ⟨hq, hq'⟩)) le_rfl

theorem zero_extra_iff :
    (∃ f : W → A, (∀ w, R w (f w)) ∧ μ.cond (Setoid.ker s) (Setoid.ker f) = 0) ↔
      Sufficient R (Setoid.ker s) := by
  simp_rw [μ.cond_zero_iff]
  exact (sufficient_iff_policy R (Setoid.ker s)).symm

end R39
end STE.Operational
