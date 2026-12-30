import Ste.Operational.SharedDecision.Binary

/-!
# Exact finite integration of linear combinations of threshold payoffs

Split at the finitely many knots. Each affine piece is integrated by the
trapezoid rule. The resulting linear functional on all functions is only
asserted to be exact on the specified hinges and their linear span.
-/
noncomputable section
namespace STE.Operational.SharedDecision
open Finset
open scoped Classical

def primitive (x t : ℝ) := x * t + (max (t - x) 0)^2 / 2

private def trapezoid (l u : ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun g := (u - l) * (g l + g u) / 2
  map_add' _ _ := by simp only [Pi.add_apply]; ring
  map_smul' _ _ := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Every function has a sample at least as high as its quadrature average.
For each listed hinge the quadrature equals the primitive difference. -/
theorem quadrature (s : Finset ℝ) (l u : ℝ) (h : l ≤ u) :
    ∃ A : (ℝ → ℝ) →ₗ[ℝ] ℝ,
      (∀ g, ∃ t ∈ insert l (insert u s), t ∈ Set.Icc l u ∧ A g ≤ (u-l) * g t) ∧
      ∀ x, x ∈ s ∨ x ≤ l ∨ u ≤ x →
        A (fun t => max x t) = primitive x u - primitive x l := by
  induction s using Finset.induction_on generalizing l u with
  | empty =>
    refine ⟨trapezoid l u, ?_, ?_⟩
    · intro g
      rcases le_total (g l) (g u) with k | k
      · refine ⟨u, by simp, ⟨h, le_rfl⟩, ?_⟩
        change (u-l) * (g l + g u) / 2 ≤ _
        linarith [mul_le_mul_of_nonneg_left k (sub_nonneg.mpr h)]
      · refine ⟨l, by simp, ⟨le_rfl, h⟩, ?_⟩
        change (u-l) * (g l + g u) / 2 ≤ _
        linarith [mul_le_mul_of_nonneg_left k (sub_nonneg.mpr h)]
    · intro x hx
      change (u-l) * (max x l + max x u) / 2 = _
      unfold primitive
      rcases hx with hx | hx | hx
      · simp at hx
      · rw [max_eq_right hx, max_eq_right (hx.trans h),
          max_eq_left (sub_nonneg.mpr (hx.trans h)), max_eq_left (sub_nonneg.mpr hx)]
        ring
      · rw [max_eq_left hx, max_eq_left (h.trans hx),
          max_eq_right (sub_nonpos.mpr hx), max_eq_right (sub_nonpos.mpr (h.trans hx))]
        ring
  | @insert z s _ ih =>
    by_cases hz : z ≤ l ∨ u ≤ z
    · obtain ⟨A, ha, he⟩ := ih l u h
      refine ⟨A, ?_, ?_⟩
      · intro g
        obtain ⟨t, ht, ht', hA⟩ := ha g
        exact ⟨t, by simp only [mem_insert] at ht ⊢; tauto, ht', hA⟩
      · intro x hx
        apply he
        simp only [mem_insert] at hx
        rcases hx with (rfl | hx) | hx
        · exact .inr hz
        · exact .inl hx
        · exact .inr hx
    push Not at hz
    obtain ⟨A, ha, he⟩ := ih l z hz.1.le
    obtain ⟨B, hb, hf⟩ := ih z u hz.2.le
    refine ⟨A + B, ?_, ?_⟩
    · intro g
      obtain ⟨v, hv, hv', hA⟩ := ha g
      obtain ⟨w, hw, hw', hB⟩ := hb g
      rcases le_total (g v) (g w) with k | k
      · refine ⟨w, by simp only [mem_insert] at hw ⊢; tauto,
          ⟨hz.1.le.trans hw'.1, hw'.2⟩, ?_⟩
        rw [LinearMap.add_apply]
        linarith [mul_le_mul_of_nonneg_left k (sub_nonneg.mpr hz.1.le)]
      · refine ⟨v, by simp only [mem_insert] at hv ⊢; tauto,
          ⟨hv'.1, hv'.2.trans hz.2.le⟩, ?_⟩
        rw [LinearMap.add_apply]
        linarith [mul_le_mul_of_nonneg_left k (sub_nonneg.mpr hz.2.le)]
    · intro x hx
      simp only [mem_insert] at hx
      have h₁ : x ∈ s ∨ x ≤ l ∨ z ≤ x := by
        rcases hx with (rfl | hs) | hl | hu
        · exact .inr (.inr le_rfl)
        · exact .inl hs
        · exact .inr (.inl hl)
        · exact .inr (.inr (hz.2.le.trans hu))
      have h₂ : x ∈ s ∨ x ≤ z ∨ u ≤ x := by
        rcases hx with (rfl | hs) | hl | hu
        · exact .inr (.inl le_rfl)
        · exact .inl hs
        · exact .inr (.inl (hl.trans hz.1.le))
        · exact .inr (.inr hu)
      rw [LinearMap.add_apply, he x h₁, hf x h₂]
      ring

end STE.Operational.SharedDecision
