import Ste.Operational.Literature.R02.Metric

/-!
# Two questions about time in the R02 reprint

1. Normalize finite block distance by length. Every fixed finite ensemble
of paths has zero limiting distance, even when paths cannot be recovered.
2. Compare invertible recodings of two-sided streams with recodings that
preserve the information available at each deadline in both directions.

The second model imposes causality, without a finite-state restriction.
-/

namespace STE.Operational.Shannon

open Filter Topology

section Rate
variable {Ω A B : Type*} [Fintype Ω] (μ : Law Ω)

/-- Uniform bound independent of the length or alphabet of the readings. -/
theorem bounded_information (P Q : Setoid Ω) : μ.rho P Q ≤ 2 * μ.H ⊥ := by
  rw [μ.rho_eq]
  linarith [μ.H_nonneg P, μ.H_nonneg Q, μ.H_antitone (show ⊥ ≤ P ⊓ Q from bot_le)]

theorem finite_rate_zero (P Q : ℕ → Setoid Ω) :
    Tendsto (fun n => μ.rho (P n) (Q n) / (n : ℝ)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_natCast_atTop_atTop.const_div_atTop (2 * μ.H ⊥)) ?_ ?_
  · exact fun n => div_nonneg (μ.rho_nonneg _ _) (Nat.cast_nonneg _)
  · exact fun n => div_le_div_of_nonneg_right (bounded_information μ _ _) (Nat.cast_nonneg _)

abbrev prefixPartition (f : Ω → ℕ → A) (n : ℕ) :=
  Setoid.ker (fun w => fun i : Fin n => f w i.val)

theorem prefix_rate_zero (f : Ω → ℕ → A) (g : Ω → ℕ → B) :
    Tendsto (fun n => μ.rho (prefixPartition f n) (prefixPartition g n) / (n : ℝ))
      atTop (𝓝 0) :=
  finite_rate_zero μ _ _

noncomputable def fairBit : Law Bool where
  w _ := 1/2
  pos _ := by norm_num
  total := by norm_num

def repeated (b : Bool) (_ : ℕ) := b
def silent (_ : Bool) (_ : ℕ) := false

/-- Even the whole silent stream cannot recover a shared but unknown bit. -/
theorem rate_does_not_separate (ν : Law Bool) :
    Tendsto (fun n => ν.rho (prefixPartition repeated n) (prefixPartition silent n) / (n : ℝ))
      atTop (𝓝 0) ∧ ¬ Abstracts silent repeated := by
  refine ⟨prefix_rate_zero ν repeated silent, ?_⟩
  intro h
  have he := (abstracts_iff _ _).mp h (show (Setoid.ker silent) false true from rfl)
  exact Bool.false_ne_true (congrFun (Setoid.ker_def.mp he) 0)

theorem fair_bit_example :
    Tendsto (fun n => fairBit.rho (prefixPartition repeated n) (prefixPartition silent n) / (n : ℝ))
      atTop (𝓝 0) ∧ ¬ Abstracts silent repeated := rate_does_not_separate fairBit

end Rate

namespace Deadline

variable {A B Ω : Type*}
abbrev Stream (A : Type*) := ℤ → A

def past (t : ℤ) (x : Stream A) := fun i : Set.Iic t => x i.val

/-- The complete lattice order of available observations at each time.
The dual order places the more informative reading above the less informative one. -/
abbrev Filtration (Ω : Type*) := ℤ →o (Setoid Ω)ᵒᵈ

def history (f : Ω → Stream A) : Filtration Ω where
  toFun t := OrderDual.toDual (Setoid.ker (past t ∘ f))
  monotone' := by
    intro t u h x y hxy
    apply Setoid.ker_def.mpr
    funext i
    exact congrFun (Setoid.ker_def.mp hxy) ⟨i.val, le_trans i.property h⟩

theorem deadline_order (f : Ω → Stream A) (g : Ω → Stream B) :
    history g ≤ history f ↔ ∀ t, Abstracts (past t ∘ f) (past t ∘ g) := by
  simp only [abstracts_iff]
  rfl

theorem joint_history (f : Ω → Stream A) (g : Ω → Stream B) :
    history (fun w i => (f w i, g w i)) = history f ⊔ history g := by
  apply DFunLike.ext
  intro t
  apply Setoid.ext
  intro x y
  change (past t (fun i => (f x i, g x i)) = past t (fun i => (f y i, g y i))) ↔
    past t (f x) = past t (f y) ∧ past t (g x) = past t (g y)
  exact ⟨fun h => ⟨funext fun i => congrArg Prod.fst (congrFun h i),
    funext fun i => congrArg Prod.snd (congrFun h i)⟩,
    fun ⟨h,k⟩ => funext fun i => Prod.ext (congrFun h i) (congrFun k i)⟩

/-- Every increasing family of partitions is realizable by a stream of
block labels. The alphabet is a disjoint union indexed by the deadline. -/
noncomputable def realize (F : Filtration Ω) (w : Ω) : Stream (Σ t : ℤ, Quotient (OrderDual.ofDual (F t))) :=
  fun t => ⟨t, Quotient.mk _ w⟩

theorem history_realize (F : Filtration Ω) : history (realize F) = F := by
  apply DFunLike.ext
  intro t
  apply Setoid.ext
  intro x y
  constructor
  · intro h
    have he := congrFun (Setoid.ker_def.mp h) (⟨t, Set.mem_Iic.mpr le_rfl⟩ : Set.Iic t)
    exact Quotient.exact (eq_of_heq (Sigma.mk.inj he).2)
  · intro h
    apply Setoid.ker_def.mpr
    funext i
    have hh : OrderDual.ofDual (F t) ≤ OrderDual.ofDual (F i.val) := F.monotone i.property
    exact congrArg (Sigma.mk i.val) (Quotient.sound (hh h))

def delayFree (A : Type*) : Subgroup (Equiv.Perm (Stream A)) where
  carrier := {e | ∀ (t : ℤ) (x y : Stream A), past t (e x) = past t (e y) ↔ past t x = past t y}
  one_mem' := by intro _ _ _; rfl
  mul_mem' := by
    intro f g hf hg t x y
    exact (hf t (g x) (g y)).trans (hg t x y)
  inv_mem' := by
    intro f hf t x y
    simpa using (hf t (f.symm x) (f.symm y)).symm

theorem invariant (f : Ω → Stream A) {e : Equiv.Perm (Stream A)} (he : e ∈ delayFree A) :
    history (e ∘ f) = history f := by
  apply DFunLike.ext
  intro t
  exact Setoid.ext (fun x y => he t (f x) (f y))

def delay (A : Type*) : Equiv.Perm (Stream A) where
  toFun x t := x (t - 1)
  invFun x t := x (t + 1)
  left_inv x := by funext t; simp
  right_inv x := by funext t; simp

theorem delay_not_in_group : delay Bool ∉ delayFree Bool := by
  intro he
  let x : Stream Bool := fun _ => false
  let y : Stream Bool := fun i => decide (i = 0)
  have h : past 0 (delay Bool x) = past 0 (delay Bool y) := by
    funext i
    have hi : i.val ≤ 0 := i.property
    change false = decide (i.val - 1 = 0)
    simp [show i.val - 1 ≠ 0 by omega]
  exact Bool.false_ne_true (congrFun ((he 0 x y).mp h) ⟨0, Set.mem_Iic.mpr le_rfl⟩)

end Deadline
end STE.Operational.Shannon
