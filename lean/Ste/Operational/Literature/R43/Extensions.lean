import Ste.Operational.Literature.R02.Entropy
import Ste.Operational.ObservationSections

/-!
# Extension multiplicity and contextual Shannon entropy

A finite classical comparison prompted by R43 §4 and R44 Definition 7.2.3.
A block consists of the feasible extensions of a realized reading.
The count bound allows dependent choices. All logarithms are natural.
-/
noncomputable section
namespace STE.Operational.Extensions
open Shannon Shannon.Law Finset
open scoped Classical

variable {W : Type*} [Fintype W] (μ : Law W) (P : Setoid W)

def count (x : W) : ℝ := (block P x).card

theorem count_pos (x : W) : 0 < count P x := by
  have h : 0 < (block P x).card :=
    Finset.card_pos.mpr ⟨x, (mem_block _).mpr (P.refl x)⟩
  unfold count
  exact_mod_cast h

theorem count_const {x y : W} (h : P.r x y) : count P x = count P y := by
  have he : block P x = block P y := by
    ext z
    rw [mem_block, mem_block]
    exact ⟨P.trans' (P.symm' h), P.trans' h⟩
  rw [count, count, he]

def logExtensions := ∑ x, μ.w x * Real.log (count P x)

/-- Replace the weights within each fiber by their average. -/
def flat (x : W) := μ.mass P x / count P x

theorem flat_pos (x : W) : 0 < flat μ P x := div_pos (μ.mass_pos P x) (count_pos P x)

theorem flat_total : ∑ x, flat μ P x = 1 := by
  have e (y : W) : (∑ x ∈ block P y, (count P x)⁻¹) = 1 := by
    calc
      _ = ∑ _x ∈ block P y, (count P y)⁻¹ :=
        sum_congr rfl fun x hx => congrArg Inv.inv (count_const P ((mem_block _).mp hx)).symm
      _ = 1 := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ (count_pos P y).ne'
  calc
    _ = ∑ x, (count P x)⁻¹ * μ.mass P x := by
      simp only [flat, div_eq_inv_mul]
    _ = ∑ y, μ.w y * ∑ x ∈ block P y, (count P x)⁻¹ :=
      μ.integrate_mass P univ (fun x => (count P x)⁻¹)
    _ = 1 := by simp only [e, mul_one, μ.total]

theorem mass_point (x : W) : μ.mass ⊥ x = μ.w x := by
  have h : block ⊥ x = {x} := by
    ext y
    rw [mem_block, mem_singleton]
    exact eq_comm
  rw [mass, h, sum_singleton]

def term (x : W) := μ.w x * Real.log (flat μ P x / μ.w x)

theorem gap :
    μ.cond P ⊥ - logExtensions μ P = ∑ x, term μ P x := by
  unfold Law.cond logExtensions term
  rw [inf_bot_eq, ← sum_neg_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [mass_point, Real.log_div (μ.pos x).ne' (μ.mass_pos P x).ne',
    Real.log_div (flat_pos μ P x).ne' (μ.pos x).ne', flat,
    Real.log_div (μ.mass_pos P x).ne' (count_pos P x).ne']
  ring

theorem term_le (x : W) : term μ P x ≤ flat μ P x - μ.w x := by
  have h := μ.pos x
  have hlog := Real.log_le_sub_one_of_pos (div_pos (flat_pos μ P x) h)
  refine (mul_le_mul_of_nonneg_left hlog h.le).trans_eq ?_
  rw [mul_sub, mul_div_cancel₀ _ h.ne', mul_one]

theorem term_lt (x : W) (hne : flat μ P x ≠ μ.w x) :
    term μ P x < flat μ P x - μ.w x := by
  have h := μ.pos x
  have hlog := Real.log_lt_sub_one_of_pos (div_pos (flat_pos μ P x) h)
    (fun e => hne ((div_eq_one_iff_eq h.ne').mp e))
  refine (mul_lt_mul_of_pos_left hlog h).trans_eq ?_
  rw [mul_sub, mul_div_cancel₀ _ h.ne', mul_one]

theorem remaining_le : μ.cond P ⊥ ≤ logExtensions μ P := by
  rw [← sub_nonpos, gap]
  refine (sum_le_sum (s := univ) fun x _ => term_le μ P x).trans_eq ?_
  rw [sum_sub_distrib, flat_total, μ.total, sub_self]

theorem equality_iff :
    μ.cond P ⊥ = logExtensions μ P ↔ ∀ x, μ.w x = μ.mass P x / count P x := by
  rw [← sub_eq_zero, gap]
  constructor
  · intro h x
    by_contra hn
    have hl : ∑ y, term μ P y < ∑ y, (flat μ P y - μ.w y) :=
      sum_lt_sum (fun y _ => term_le μ P y) ⟨x, mem_univ x, term_lt μ P x (Ne.symm hn)⟩
    rw [sum_sub_distrib, flat_total, μ.total, sub_self, h] at hl
    exact lt_irrefl _ hl
  · intro h
    apply sum_eq_zero
    intro x _
    rw [term, show flat μ P x = μ.w x from (h x).symm, div_self (μ.pos x).ne',
      Real.log_one, mul_zero]

theorem block_uniform_iff :
    μ.cond P ⊥ = logExtensions μ P ↔ ∀ x y, P.r x y → μ.w x = μ.w y := by
  rw [equality_iff]
  constructor
  · intro h x y e
    rw [h x, h y, μ.mass_const P e, count_const P e]
  · intro h x
    have hm : μ.mass P x = count P x * μ.w x := by
      calc
        _ = ∑ _y ∈ block P x, μ.w x := sum_congr rfl fun y hy =>
          (h x y ((mem_block _).mp hy)).symm
        _ = _ := by rw [sum_const, nsmul_eq_mul, count]
    rw [hm, mul_comm, mul_div_cancel_right₀ _ (count_pos P x).ne']

open STE.Observation
variable {V : Type*} {A : V → Type*} (T : Set (∀ v, A v)) [Fintype T]

/-- Larger scopes give more Shannon information and leave fewer feasible
extensions of every realized local section, even for correlated support. -/
theorem scope_orders (p : Law T) {U U' : Set V} (h : U ⊆ U') :
    p.H (obs T U) ≤ p.H (obs T U') ∧ ∀ x : T,
      count (obs T U') x ≤ count (obs T U) x := by
  refine ⟨p.H_antitone (obs_refines T h), fun x => ?_⟩
  have sub : block (obs T U') x ⊆ block (obs T U) x :=
    fun _ hy => (mem_block _).mpr (obs_refines T h ((mem_block _).mp hy))
  unfold count
  exact_mod_cast card_le_card sub

theorem scope_balance (p : Law T) (U : Set V) :
    p.H ⊥ ≤ p.H (obs T U) + logExtensions p (obs T U) ∧
    (p.H ⊥ = p.H (obs T U) + logExtensions p (obs T U) ↔
      ∀ x y : T, sectionMap T U x = sectionMap T U y → p.w x = p.w y) := by
  have h := p.chain_rule (obs T U) ⊥
  rw [inf_bot_eq] at h
  rw [h, add_le_add_iff_left, add_right_inj, block_uniform_iff, ← section_kernel]
  exact ⟨remaining_le _ _, Iff.rfl⟩

end STE.Operational.Extensions
