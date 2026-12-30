import Ste.Operational.Synthesis
import Ste.Operational.InformationExamples

/-! Same square, different laws. Missing cells and extra common information
give two further independent controls. -/
noncomputable section
namespace STE.Operational.InformationExamples

open STE.Observation STE.Operational.Incidence STE.Operational.Shannon
open scoped Classical

theorem mass_point {X : Type*} [Fintype X] (μ : Law X) (x : X) :
    μ.mass ⊥ x = μ.w x := by
  have : Law.block ⊥ x = {x} := by
    ext y
    rw [Law.mem_block, Finset.mem_singleton]
    exact eq_comm
  rw [Law.mass, this, Finset.sum_singleton]

def squareEquiv : square ≃ Bool × Bool where
  toFun x := (x.val 0, x.val 1)
  invFun x := ⟨![x.1,x.2], by simp [square]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl

def square_law (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : 2*(a+b) = 1) : Law square where
  w x := if x.val 0 = x.val 1 then a else b
  pos x := by split <;> assumption
  total := by
    rw [← Equiv.sum_comp squareEquiv.symm, Fintype.sum_prod_type]
    simp [squareEquiv]
    linarith

def uniform := square_law (1/4) (1/4) (by norm_num) (by norm_num) (by norm_num)
def biased := square_law (3/8) (1/8) (by norm_num) (by norm_num) (by norm_num)

theorem uniform_square :
    uniform.logClass (P square) (Q square) = 0 ∧
    uniform.conditionalInfo (P square) (Q square) = 0 ∧
    Module.finrank ℚ (H1 (P square) (Q square)) = 1 := by
  have h : uniform.logClass (P square) (Q square) = 0 := by
    refine (uniform.class_zero_iff _ _).mpr
      ⟨fun _ => Real.log (1/4), fun _ => 0, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩
    intro x
    rw [joint_bot, mass_point, add_zero]
    simp [uniform, square_law]
  exact ⟨h, (uniform.conditional_info_bridge _ _).mpr
    ⟨((glue_support _ _ _).mp square_success.2).2,h⟩, square_H1⟩

theorem biased_square : biased.logClass (P square) (Q square) ≠ 0 := by
  intro h
  obtain ⟨f,g,hf,hg,he⟩ := (biased.class_zero_iff _ _).mp h
  rw [joint_bot] at he
  simp only [mass_point] at he
  rw [P_ker] at hf
  rw [Q_ker] at hg
  have h0 : Real.log (3/8) = f sq0 + g sq0 := he sq0
  have h1 : Real.log (1/8) = f sq1 + g sq1 := he sq1
  have h2 : Real.log (1/8) = f sq2 + g sq2 := he sq2
  have h3 : Real.log (3/8) = f sq3 + g sq3 := he sq3
  have hlt : Real.log (1/8) < Real.log (3/8) := Real.log_lt_log (by norm_num) (by norm_num)
  linarith [hf sq0 sq1 rfl, hf sq2 sq3 rfl, hg sq0 sq2 rfl, hg sq1 sq3 rfl]

theorem positive_gap : PairGlues square left right ∧
    biased.H (P square ⊓ Q square) + biased.H (P square ⊔ Q square) <
      biased.H (P square) + biased.H (Q square) := by
  refine ⟨square_success.2, lt_of_le_of_ne (biased.submodular _ _) ?_⟩
  exact fun h => biased_square ((biased.information_bridge _ _).mp h).2

theorem path_gap (μ : Law path) : μ.logClass (P path) (Q path) = 0 := by
  let z : path := ⟨zero, by simp [path]⟩
  let o : path := ⟨one, by simp [path]⟩
  let t : path := ⟨two, by simp [path]⟩
  let f := fun x : path => if x.val 0 then Real.log (μ.w t) else Real.log (μ.w z)
  let g := fun x : path => if x.val 1 then Real.log (μ.w o) - Real.log (μ.w z) else 0
  refine (μ.class_zero_iff _ _).mpr ⟨f,g,?_,?_,?_⟩
  · intro x y h
    dsimp [f]
    rw [obs_iff.mp h 0 (by simp [left])]
  · intro x y h
    dsimp [g]
    rw [obs_iff.mp h 1 (by simp [right])]
  · intro ⟨x,hx⟩
    rw [joint_bot, mass_point]
    simp only [path, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> simp [f,g,z,o,t,zero,one,two]

theorem support_gap (μ : Law path) : 0 < μ.conditionalInfo (P path) (Q path) := by
  have hn : μ.conditionalInfo (P path) (Q path) ≠ 0 := by
    intro h
    exact path_failure.2.2 ((glue_support _ _ _).mpr
      ⟨path_failure.2.1, ((μ.conditional_info_bridge _ _).mp h).1⟩)
  apply lt_of_le_of_ne _ (Ne.symm hn)
  linarith [μ.entropy_slack (P path) (Q path), μ.submodular (P path) (Q path)]

theorem diagonal_gap (μ : Law diagonal) :
    μ.conditionalInfo (P diagonal) (Q diagonal) = 0 ∧ ¬ PairGlues diagonal left right := by
  have h : P diagonal = Q diagonal := by
    apply le_antisymm
    · exact le_trans (le_sup_left.trans_eq diagonal_common) bot_le
    · exact le_trans (le_sup_right.trans_eq diagonal_common) bot_le
  refine ⟨?_, diagonal_failure.2⟩
  have he := μ.entropy_slack (P diagonal) (Q diagonal)
  rw [h, inf_idem, sup_idem] at he
  rw [h]
  linarith

theorem diagonal_class (μ : Law diagonal) : μ.logClass (P diagonal) (Q diagonal) = 0 :=
  ((μ.conditional_info_bridge _ _).mp (diagonal_gap μ).1).2

theorem biased_info : 0 < biased.conditionalInfo (P square) (Q square) := by
  linarith [positive_gap.2, biased.entropy_slack (P square) (Q square)]

end STE.Operational.InformationExamples
