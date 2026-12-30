import Ste.Operational.SharedDecision.Binary

/-! # Predictive directions and the transpose in counting coordinates -/
noncomputable section
namespace STE.Operational.SharedDecision.Model
open Finset
open scoped Classical
variable (M : Model)

def changeMap := M.fine - M.coarse

def transpose : (Quotient M.P → ℝ) →ₗ[ℝ] (M.B → ℝ) where
  toFun g := ∑ a, g a • M.shift a
  map_add' _ _ := by simp [add_smul, sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum, mul_smul]

theorem changeMap_apply (h : M.B → ℝ) (a : Quotient M.P) :
    M.changeMap h a = ∑ b, h b * M.shift a b := by
  let e (b : M.B) : M.B → ℝ := fun j => if j = b then 1 else 0
  have he : (∑ b, h b • e b) = h := by
    ext j
    simp [Finset.sum_apply, e]
  conv => lhs; rw [← he]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

theorem transpose_pairing (h : M.B → ℝ) (g : Quotient M.P → ℝ) :
    (∑ a, g a * M.changeMap h a) = ∑ b, M.transpose g b * h b := by
  simp only [changeMap_apply, transpose, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  ring

/-- SD1. This is the ordinary transpose, without probability weights. -/
theorem range_transpose : LinearMap.range M.transpose = M.directions := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    refine ⟨fun i => if a = i then 1 else 0, ?_⟩
    simp [transpose, ite_smul]

theorem rank_eq : M.rank = Module.finrank ℝ (LinearMap.range M.transpose) := by
  rw [range_transpose]; rfl

end STE.Operational.SharedDecision.Model
