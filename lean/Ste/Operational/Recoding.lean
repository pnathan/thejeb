import Ste.Operational.TaskOutcome
import Mathlib.Algebra.Module.Rat

/-! Rational recodings of local additive action tables. -/
namespace STE.Operational.TaskData

variable {T X : Type*} (c : T → X → ℚ) (P : Setoid T) (Q : Setoid X)

def affineRecode (a b : ℚ) (c : T → X → ℚ) (t : T) (x : X) : ℚ := a * c t x + b

/-- Every affine map preserves local additive realizations; the offset is assigned left. -/
theorem affine_recode_forward (a b : ℚ) (h : LocalSum c P Q) :
    LocalSum (affineRecode a b c) P Q := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  refine ⟨fun t => a * u t + b, fun x => a * v x, ?_, ?_, ?_⟩
  · intro s t hst
    exact congrArg (fun z => a * z + b) (hu s t hst)
  · intro x y hxy
    exact congrArg (fun z => a * z) (hv x y hxy)
  · intro t x
    dsimp [affineRecode]
    rw [he]
    ring

/-- An invertible affine recoding preserves and reflects realization. -/
theorem affine_recode (a b : ℚ) (ha : a ≠ 0) :
    LocalSum (affineRecode a b c) P Q ↔ LocalSum c P Q := by
  constructor
  · intro h
    have hr := affine_recode_forward (affineRecode a b c) P Q a⁻¹ (-a⁻¹ * b) h
    have he : affineRecode a⁻¹ (-a⁻¹ * b) (affineRecode a b c) = c := by
      funext t x
      simp only [affineRecode]
      field_simp
      ring
    rwa [he] at hr
  · exact affine_recode_forward c P Q a b

/-- The recoded table still splits into a row and a column potential. -/
def PreservesAdditive2 (r : ℚ → ℚ) : Prop :=
  ∀ c : Bool → Bool → ℚ,
    (∃ u v : Bool → ℚ, ∀ t x, c t x = u t + v x) →
      ∃ u v : Bool → ℚ, ∀ t x, r (c t x) = u t + v x

/-- The four entries 0, x, y, x+y force the recoding's affine Cauchy equation. -/
theorem recode_cauchy (r : ℚ → ℚ) (h : PreservesAdditive2 r) (x y : ℚ) :
    r (x + y) + r 0 = r x + r y := by
  let u : Bool → ℚ := fun t => if t then x else 0
  let v : Bool → ℚ := fun t => if t then y else 0
  let c : Bool → Bool → ℚ := fun t s => u t + v s
  obtain ⟨p,q,hp⟩ := h c ⟨u,v,fun _ _ => rfl⟩
  have h00 := hp false false
  have h10 := hp true false
  have h01 := hp false true
  have h11 := hp true true
  simp [c,u,v] at h00 h10 h01 h11
  linarith

/-- Rational additivity leaves no non-affine solutions, without regularity assumptions. -/
theorem affine_necessary (r : ℚ → ℚ) (h : PreservesAdditive2 r) :
    ∃ a b : ℚ, ∀ x, r x = a * x + b := by
  let g : ℚ →+ ℚ := {
    toFun := fun x => r x - r 0
    map_zero' := by simp
    map_add' := by
      intro x y
      have hc := recode_cauchy r h x y
      linarith }
  refine ⟨g 1, r 0, fun x => ?_⟩
  have hg : g x = x * g 1 := by
    have hh := map_rat_smul g x (1 : ℚ)
    simpa only [smul_eq_mul, mul_one] using hh
  change r x - r 0 = x * g 1 at hg
  linarith

/-- Two-by-two preservation characterizes all affine rational maps, including
constant maps; nonzero slope is additionally necessary for invertibility. -/
theorem preserves_additive2_iff (r : ℚ → ℚ) :
    PreservesAdditive2 r ↔ ∃ a b : ℚ, ∀ x, r x = a * x + b := by
  constructor
  · exact affine_necessary r
  · rintro ⟨a,b,hab⟩ c ⟨u,v,h⟩
    refine ⟨fun t => a * u t + b, fun x => a * v x, ?_⟩
    intro t x
    rw [hab, h]
    ring

end STE.Operational.TaskData
