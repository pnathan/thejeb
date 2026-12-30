import Ste.Operational.EntropyEquality
import Ste.Operational.Literature.R02.Weighted

/-!
# Cross ratios and component marginals

An additive logarithmic potential implies multiplicative factorization on
occupied cells. With full support within each component, summing the resulting
cross-ratio identities gives the conditional product formula.
-/

noncomputable section

namespace STE.Operational.Shannon.Law

open scoped Classical
open Finset STE.Operational.Incidence

variable {Ω : Type*} [Fintype Ω] (μ : Law Ω) (P Q : Setoid Ω)

theorem log_factor (h : μ.logClass P Q = 0) :
    ∃ u : Quotient P → ℝ, ∃ v : Quotient Q → ℝ, ∀ e : Edge P Q,
      Real.log (μ.blockMass (P ⊓ Q) e) = u (leftBlock P Q e) + v (rightBlock P Q e) := by
  obtain ⟨u, v, hu, hv, hw⟩ := (μ.class_zero_iff P Q).mp h
  refine ⟨Quotient.lift u hu, Quotient.lift v hv, ?_⟩
  intro e
  induction e using Quotient.ind with
  | _ x =>
    rw [blockMass_mk]
    exact hw x

theorem cross_ratio (h : μ.logClass P Q = 0) {a c : Quotient P} {b d : Quotient Q}
    (hab : Hit P Q a b) (hcd : Hit P Q c d) (had : Hit P Q a d) (hcb : Hit P Q c b) :
    μ.jointMass P Q a b * μ.jointMass P Q c d = μ.jointMass P Q a d * μ.jointMass P Q c b := by
  obtain ⟨u, v, he⟩ := μ.log_factor P Q h
  have factor {a : Quotient P} {b : Quotient Q} (hit : Hit P Q a b) :
      μ.jointMass P Q a b = Real.exp (u a) * Real.exp (v b) := by
    obtain ⟨e, hl, hr⟩ := hit
    induction e using Quotient.ind with
    | _ x =>
      have ha : Quotient.mk P x = a := Sum.inl.inj hl
      have hb : Quotient.mk Q x = b := Sum.inr.inj hr
      rw [← ha, ← hb]
      change μ.jointMass P Q (leftBlock P Q (Quotient.mk _ x))
        (rightBlock P Q (Quotient.mk _ x)) = _
      rw [joint_hit, ← Real.exp_add]
      exact (Real.exp_log (μ.block_pos _ _)).symm.trans (congrArg Real.exp (he (Quotient.mk _ x)))
  rw [factor hab, factor hcd, factor had, factor hcb]
  ring

theorem cross_full (hf : Full P Q) (hz : μ.logClass P Q = 0)
    {a c : Quotient P} {b d : Quotient Q}
    (hab : commonLabel P Q (.inl a) = commonLabel P Q (.inr b))
    (hac : commonLabel P Q (.inl a) = commonLabel P Q (.inl c))
    (had : commonLabel P Q (.inl a) = commonLabel P Q (.inr d)) :
    μ.jointMass P Q a b * μ.jointMass P Q c d = μ.jointMass P Q a d * μ.jointMass P Q c b :=
  μ.cross_ratio P Q hz (hf a b hab) (hf c d (hac.symm.trans had)) (hf a d had)
    (hf c b (hac.symm.trans hab))

/-- Left vertices of the given common component. -/
def componentLeft (k : Common P Q) : Finset (Quotient P) :=
  univ.filter fun c => commonLabel P Q (.inl c) = k

/-- Right vertices of the given common component. -/
def componentRight (k : Common P Q) : Finset (Quotient Q) :=
  univ.filter fun d => commonLabel P Q (.inr d) = k

theorem cross_sum (hf : Full P Q) (hz : μ.logClass P Q = 0)
    {a : Quotient P} {b : Quotient Q} {k : Common P Q}
    (ha : commonLabel P Q (.inl a) = k) (hb : commonLabel P Q (.inr b) = k) :
    μ.jointMass P Q a b * (∑ c ∈ componentLeft P Q k, ∑ d ∈ componentRight P Q k, μ.jointMass P Q c d) =
      (∑ d ∈ componentRight P Q k, μ.jointMass P Q a d) *
        (∑ c ∈ componentLeft P Q k, μ.jointMass P Q c b) := by
  rw [mul_comm (∑ d ∈ componentRight P Q k, _)]
  simp only [sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro c hc
  apply sum_congr rfl
  intro d hd
  rw [mul_comm (μ.jointMass P Q c b)]
  exact μ.cross_full P Q hf hz (ha.trans hb.symm)
    (ha.trans (mem_filter.mp hc).2.symm) (ha.trans (mem_filter.mp hd).2.symm)

theorem jointMass_of_ne_label {a : Quotient P} {b : Quotient Q}
    (h : commonLabel P Q (.inl a) ≠ commonLabel P Q (.inr b)) :
    μ.jointMass P Q a b = 0 :=
  le_antisymm (le_of_not_gt fun hp => h ((μ.reference_pos P Q a b).mp (μ.dominated P Q hp)))
    (μ.jointMass_nonneg P Q a b)

theorem trim_marginal_left (a : Quotient P) :
    ∑ d ∈ componentRight P Q (commonLabel P Q (.inl a)), μ.jointMass P Q a d =
      μ.blockMass P a := by
  rw [← μ.marginal_left P Q]
  apply sum_subset (filter_subset _ _)
  intro d _ hd
  apply μ.jointMass_of_ne_label P Q
  intro he
  exact hd (mem_filter.mpr ⟨mem_univ _, he.symm⟩)

theorem trim_marginal_right (b : Quotient Q) :
    ∑ c ∈ componentLeft P Q (commonLabel P Q (.inr b)), μ.jointMass P Q c b =
      μ.blockMass Q b := by
  rw [← μ.marginal_right P Q]
  apply sum_subset (filter_subset _ _)
  intro c _ hc
  apply μ.jointMass_of_ne_label P Q
  intro he
  exact hc (mem_filter.mpr ⟨mem_univ _, he⟩)

theorem component_total (k : Common P Q) :
    ∑ c ∈ componentLeft P Q k, ∑ d ∈ componentRight P Q k, μ.jointMass P Q c d =
      μ.blockMass (P ⊔ Q) k := by
  calc
    _ = ∑ c ∈ componentLeft P Q k, μ.blockMass P c := by
      apply sum_congr rfl
      intro c hc
      have he : commonLabel P Q (.inl c) = k := (mem_filter.mp hc).2
      rw [← he, μ.trim_marginal_left P Q]
    _ = _ := μ.component_mass_left P Q k

theorem reference_of_class (hf : Full P Q) (hz : μ.logClass P Q = 0)
    (a : Quotient P) (b : Quotient Q) : μ.jointMass P Q a b = μ.reference P Q a b := by
  by_cases hab : commonLabel P Q (.inl a) = commonLabel P Q (.inr b)
  · rw [reference, if_pos hab]
    apply (eq_div_iff (μ.block_pos _ _).ne').mpr
    have h := μ.cross_sum P Q hf hz (a := a) (b := b) rfl hab.symm
    rw [μ.component_total P Q, μ.trim_marginal_left P Q, hab, μ.trim_marginal_right P Q] at h
    rwa [hab]
  · rw [reference, if_neg hab, μ.jointMass_of_ne_label P Q hab]

end STE.Operational.Shannon.Law
