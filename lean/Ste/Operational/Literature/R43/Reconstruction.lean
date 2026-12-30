import Ste.Operational.Literature.R21.Entropy
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Reconstruction from labeled singleton entropies

For a strictly positive law on at least three worlds, the entropies of
the singleton-versus-complement readings determine the full law.
-/

noncomputable section

namespace STE.Operational.Shannon

open scoped Classical
open Finset

variable {Ω : Type*} [Fintype Ω]

/-- The Boolean reading detecting one specified world. -/
def singletonReading (x y : Ω) : Bool := decide (y = x)

theorem singleton_entropy (p : Law Ω) (x : Ω) :
    p.H (Setoid.ker (singletonReading x)) = Real.binEntropy (p.w x) := by
  let q := (R21.Law.ofShannon p).push (singletonReading x)
  rw [← R21.Law.entropy_push_ofShannon]
  change q.entropy = _
  have ht : q.w true = p.w x := by
    change (∑ y, if singletonReading x y = true then p.w y else 0) = _
    rw [sum_eq_single x]
    · simp [singletonReading]
    · intro y _ hy
      simp [singletonReading, hy]
    · simp
  have hf : q.w false = 1 - p.w x := by
    have he := q.total
    rw [Fintype.sum_bool, ht] at he
    linarith
  rw [R21.Law.entropy, Fintype.sum_bool, ht, hf]
  simp only [R21.Law.entropyTerm_eq, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, neg_mul]

/-- On the probability interval, the only ambiguity of binary entropy is complementation. -/
theorem binEntropy_eq_iff {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Real.binEntropy r = Real.binEntropy s ↔ r = s ∨ r = 1 - s := by
  have folded_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      min t (1 - t) ∈ Set.Icc (0 : ℝ) 2⁻¹ := by
    refine ⟨le_min ht.1 (sub_nonneg.mpr ht.2), ?_⟩
    rcases le_total t (1 - t) with h | h
    · rw [min_eq_left h]
      norm_num
      linarith
    · rw [min_eq_right h]
      norm_num
      linarith
  have folded_entropy (t : ℝ) : Real.binEntropy (min t (1 - t)) = Real.binEntropy t := by
    rcases le_total t (1 - t) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, Real.binEntropy_one_sub]
  constructor
  · intro h
    have he := Real.binEntropy_strictMonoOn.injOn (folded_mem hr) (folded_mem hs)
      ((folded_entropy r).trans (h.trans (folded_entropy s).symm))
    rcases le_total r (1 - r) with h₁ | h₁ <;> rcases le_total s (1 - s) with h₂ | h₂
    · exact Or.inl (by simpa only [min_eq_left h₁, min_eq_left h₂] using he)
    · exact Or.inr (by simpa only [min_eq_left h₁, min_eq_right h₂] using he)
    · rw [min_eq_right h₁, min_eq_left h₂] at he
      exact Or.inr (by linarith)
    · rw [min_eq_right h₁, min_eq_right h₂] at he
      exact Or.inl (by linarith)
  · rintro (rfl | rfl)
    · rfl
    · exact Real.binEntropy_one_sub s

private theorem weight_mem_unit (p : Law Ω) (x : Ω) : p.w x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(p.pos x).le, (single_le_sum (f := p.w) (fun y _ => (p.pos y).le) (mem_univ x)).trans_eq p.total⟩

private theorem pair_weight_lt_one (p : Law Ω) {a b c : Ω}
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) : p.w a + p.w b < 1 := by
  have h : (∑ x ∈ ({a, b, c} : Finset Ω), p.w x) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => (p.pos x).le)).trans_eq p.total
  simp [hab, Ne.symm hca, Ne.symm hcb] at h
  linarith [p.pos c]

/-- Labeled singleton entropies determine every probability on a support of size at least three. -/
theorem reconstruct_weights (hcard : 3 ≤ Fintype.card Ω) (p q : Law Ω)
    (h : ∀ x, p.H (Setoid.ker (singletonReading x)) = q.H (Setoid.ker (singletonReading x))) :
    ∀ x, p.w x = q.w x := by
  have hamb (x : Ω) : p.w x = q.w x ∨ p.w x = 1 - q.w x := by
    have hx := h x
    rw [singleton_entropy, singleton_entropy] at hx
    exact (binEntropy_eq_iff (weight_mem_unit p x) (weight_mem_unit q x)).mp hx
  intro a
  by_contra ha
  have hbexists : ∃ b : Ω, b ≠ a ∧ p.w b ≠ q.w b := by
    by_contra hn
    have he : ∑ x ∈ univ.erase a, p.w x = ∑ x ∈ univ.erase a, q.w x := by
      apply sum_congr rfl
      intro x hx
      by_contra hc
      exact hn ⟨x, (mem_erase.mp hx).1, hc⟩
    have hp := sum_erase_add univ p.w (mem_univ a)
    have hq := sum_erase_add univ q.w (mem_univ a)
    rw [p.total] at hp
    rw [q.total] at hq
    exact ha (by linarith)
  obtain ⟨b, hba, hb⟩ := hbexists
  have hcexists : ∃ c : Ω, c ∉ ({a, b} : Finset Ω) := by
    by_contra! hn
    have hsub : (univ : Finset Ω) ⊆ {a, b} := fun x _ => hn x
    have hc := card_le_card hsub
    simp [Ne.symm hba] at hc
    omega
  obtain ⟨c, hc⟩ := hcexists
  have hca : c ≠ a := fun he => hc (by simp [he])
  have hcb : c ≠ b := fun he => hc (by simp [he])
  have hp := pair_weight_lt_one p hba.symm hca hcb
  have hq := pair_weight_lt_one q hba.symm hca hcb
  linarith [(hamb a).resolve_left ha, (hamb b).resolve_left hb]

theorem reconstruct_law (hcard : 3 ≤ Fintype.card Ω) (p q : Law Ω)
    (h : ∀ x, p.H (Setoid.ker (singletonReading x)) = q.H (Setoid.ker (singletonReading x))) :
    p = q := by
  have he := funext (reconstruct_weights hcard p q h)
  cases p
  cases q
  congr

/-- A positive two-world law, indexed by the mass of `true`. -/
def twoWorldLaw (r : ℝ) (h₀ : 0 < r) (h₁ : r < 1) : Law Bool where
  w b := if b then r else 1 - r
  pos b := by cases b <;> simp [h₀, sub_pos.mpr h₁]
  total := by rw [Fintype.sum_bool]; simp

/-- Swapping two unequal world weights preserves both labeled singleton entropies. -/
theorem two_world_swap (r : ℝ) (h₀ : 0 < r) (h₁ : r < 1) (hne : r ≠ 1 - r) :
    let p := twoWorldLaw r h₀ h₁
    let q := twoWorldLaw (1 - r) (sub_pos.mpr h₁) (by linarith)
    p ≠ q ∧ ∀ x, p.H (Setoid.ker (singletonReading x)) = q.H (Setoid.ker (singletonReading x)) := by
  dsimp only
  constructor
  · intro h
    exact hne (congrArg (fun p : Law Bool => p.w true) h)
  · intro x
    rw [singleton_entropy, singleton_entropy]
    cases x <;> simp [twoWorldLaw]

end STE.Operational.Shannon
