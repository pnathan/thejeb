import Ste.Operational.Literature.R02.Entropy
import Mathlib.Topology.MetricSpace.Completion

/-!
# Shannon §§2–3 on one finite support

The distance is variation of information, in nats. The support and its
probability law are fixed. Completion in a varying family of stochastic
processes is a separate problem.
-/

noncomputable section
namespace STE.Operational.Shannon.Law

open UniformSpace

variable {Ω : Type*} [Fintype Ω] (μ : Law Ω) (P Q R : Setoid Ω)

def rho (P Q : Setoid Ω) := μ.cond P Q + μ.cond Q P

theorem rho_eq : μ.rho P Q = 2 * μ.H (P ⊓ Q) - μ.H P - μ.H Q := by
  have h := μ.chain_rule Q P
  rw [inf_comm] at h
  unfold rho
  linarith [μ.chain_rule P Q]

theorem rho_nonneg : 0 ≤ μ.rho P Q := add_nonneg (μ.cond_nonneg P Q) (μ.cond_nonneg Q P)

theorem rho_comm : μ.rho P Q = μ.rho Q P := add_comm _ _

theorem rho_zero : μ.rho P Q = 0 ↔ P = Q := by
  rw [rho, add_eq_zero_iff_of_nonneg (μ.cond_nonneg P Q) (μ.cond_nonneg Q P),
    cond_zero_iff, cond_zero_iff, le_antisymm_iff]

theorem rho_triangle : μ.rho P R ≤ μ.rho P Q + μ.rho Q R := by
  rw [rho_eq, rho_eq, rho_eq]
  have h₁ : (P ⊓ Q) ⊓ (Q ⊓ R) ≤ P ⊓ R :=
    le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
  have h₂ : (P ⊓ Q) ⊔ (Q ⊓ R) ≤ Q := sup_le inf_le_right inf_le_left
  linarith [μ.H_antitone h₁, μ.H_antitone h₂, μ.submodular (P ⊓ Q) (Q ⊓ R)]

theorem rho_reversible {A B : Type*} (f : Ω → A) (g : Ω → B) :
    μ.rho (Setoid.ker f) (Setoid.ker g) = 0 ↔ Abstracts f g ∧ Abstracts g f :=
  (μ.rho_zero _ _).trans (reversible_iff f g).symm

theorem translation_invariant {A B C D : Type*} {f : Ω → A} {g : Ω → B}
    {f' : Ω → C} {g' : Ω → D}
    (hf : Abstracts f f' ∧ Abstracts f' f) (hg : Abstracts g g' ∧ Abstracts g' g) :
    μ.rho (Setoid.ker f) (Setoid.ker g) = μ.rho (Setoid.ker f') (Setoid.ker g') := by
  rw [(reversible_iff _ _).mp hf, (reversible_iff _ _).mp hg]

theorem rho_common_detour :
    μ.rho P (P ⊔ Q) + μ.rho (P ⊔ Q) Q =
      μ.rho P Q + 2 * (μ.H P + μ.H Q - (μ.H (P ⊓ Q) + μ.H (P ⊔ Q))) := by
  rw [rho_eq, rho_eq, rho_eq, inf_eq_left.mpr le_sup_left, inf_eq_right.mpr le_sup_right]
  ring

/-- Keep the law in the type so distinct laws never assign conflicting metrics. -/
structure Element (μ : Law Ω) where
  partition : Setoid Ω

instance : MetricSpace (Element μ) where
  dist a b := μ.rho a.partition b.partition
  dist_self _ := (μ.rho_zero _ _).mpr rfl
  dist_comm _ _ := μ.rho_comm _ _
  dist_triangle _ _ _ := μ.rho_triangle _ _ _
  eq_of_dist_eq_zero := by
    rintro ⟨P⟩ ⟨Q⟩ h
    exact congrArg Element.mk ((μ.rho_zero P Q).mp h)

instance : Finite (Element μ) := by
  classical
  apply Finite.of_injective (fun e : Element μ => fun x y : Ω => decide (e.partition.r x y))
  rintro ⟨P⟩ ⟨Q⟩ h
  apply congrArg Element.mk
  apply Setoid.ext
  intro x y
  have hh : decide (P.r x y) = decide (Q.r x y) := congrFun (congrFun h x) y
  simp only [decide_eq_decide] at hh
  exact hh

theorem cauchy_iff (s : ℕ → Element μ) :
    CauchySeq s ↔ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      μ.rho (s m).partition (s n).partition < ε := Metric.cauchySeq_iff

theorem completion_surjective : Function.Surjective
    ((↑) : Element μ → Completion (Element μ)) := by
  intro x
  exact Completion.induction_on x
    (p := fun z => z ∈ Set.range ((↑) : Element μ → Completion (Element μ)))
    (Set.finite_range _).isClosed (fun a => ⟨a, rfl⟩)

theorem cauchy_stabilizes {s : ℕ → Element μ} (h : CauchySeq s) :
    ∃ a, ∀ᶠ n in Filter.atTop, s n = a := by
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete h
  rw [nhds_discrete, Filter.tendsto_pure] at ha
  exact ⟨a,ha⟩

end STE.Operational.Shannon.Law
