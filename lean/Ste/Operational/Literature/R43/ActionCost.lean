import Ste.Operational.Literature.R43.Extensions
import Ste.Operational.CompressedCost

/-! Comparing section multiplicity with the cost of a task on that section. -/
noncomputable section
namespace STE.Operational.Extensions

open Shannon Shannon.Law
open scoped Classical

variable {W : Type*} [Fintype W] (μ : Law W) (P : Setoid W)

/-- The independent-selector case of R43 Proposition 1, in nats.
Supply an actual equivalence, as the free-product formula need not hold
when the extensions are correlated. -/
theorem free_choices (x : W) {I : Type*} [Fintype I] [DecidableEq I]
    (D : I → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (e : ↥(block P x) ≃ (∀ i, D i)) :
    Real.log (count P x) = ∑ i, Real.log (Fintype.card (D i)) := by
  have hc := Fintype.card_congr e
  rw [Fintype.card_coe, Fintype.card_pi] at hc
  rw [count, hc, Nat.cast_prod]
  exact Real.log_prod fun i _ => by exact_mod_cast (Fintype.card_pos (α := D i)).ne'

theorem reading_le (Q : Setoid W) : μ.cond P Q ≤ μ.cond P ⊥ := by
  have h := μ.chain_rule P ⊥
  rw [inf_bot_eq] at h
  linarith [μ.chain_rule P Q, μ.H_antitone (show ⊥ ≤ P ⊓ Q from bot_le)]

/-- No extra reading can cost more than full recovery. Under a positive law
it costs exactly that much only when it completes the joint partition. -/
theorem reading_eq_iff (Q : Setoid W) :
    μ.cond P Q = μ.cond P ⊥ ↔ P ⊓ Q = ⊥ := by
  have h := μ.chain_rule P ⊥
  rw [inf_bot_eq] at h
  constructor
  · intro he
    by_contra hn
    have hlt := μ.H_strict (lt_of_le_of_ne (show ⊥ ≤ P ⊓ Q from bot_le) (Ne.symm hn))
    linarith [μ.chain_rule P Q]
  · intro he
    have e := μ.chain_rule P Q
    rw [he] at e
    linarith

/-- When does a reading exhaust the entire log-count budget? -/
theorem count_tight (Q : Setoid W) :
    μ.cond P Q = logExtensions μ P ↔
    P ⊓ Q = ⊥ ∧ ∀ x y, P.r x y → μ.w x = μ.w y := by
  rw [← reading_eq_iff μ P Q, ← block_uniform_iff μ P]
  have h := reading_le μ P Q
  have k := remaining_le μ P
  exact ⟨fun e => ⟨le_antisymm h (k.trans_eq e.symm), le_antisymm k (e.symm.trans_le h)⟩,
    fun e => e.1.trans e.2⟩

variable {A B : Type*} (R : W → A → Prop) (s : W → B)

/-- Conditional cost of a cheapest safe policy given the statistic. -/
def Minimum (d : ℝ) : Prop :=
  IsLeast {e : ℝ | ∃ f : W → A, (∀ w, R w (f w)) ∧
    e = μ.cond (Setoid.ker s) (Setoid.ker f)} d

theorem minimum_exists (h : ∀ w, ∃ a, R w a) :
    ∃ d : ℝ, Minimum μ R s d := by
  obtain ⟨f, hf, _, hlo⟩ := R39.incremental_minimum μ R s h
  refine ⟨_, ⟨f, hf, rfl⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  let J := Setoid.ker (fun w => (s w, g w))
  obtain ⟨hs, hR⟩ := (R39.joint_policy R s J).mpr ⟨g, hg, le_rfl⟩
  exact hlo ⟨J, hs, hR, (R39.policy_gap μ s g).symm⟩

theorem min_bounds {d : ℝ} (hd : Minimum μ R s d) :
    0 ≤ d ∧ d ≤ μ.cond (Setoid.ker s) ⊥ ∧
    μ.cond (Setoid.ker s) ⊥ ≤ logExtensions μ (Setoid.ker s) := by
  obtain ⟨f, _, rfl⟩ := hd.1
  exact ⟨μ.cond_nonneg _ _, reading_le _ _ _, remaining_le _ _⟩

theorem min_zero {d : ℝ} (hd : Minimum μ R s d) :
    d = 0 ↔ Sufficient R (Setoid.ker s) := by
  rw [← R39.zero_extra_iff μ R s]
  constructor
  · obtain ⟨f, hf, rfl⟩ := hd.1
    exact fun e => ⟨f, hf, e⟩
  · rintro ⟨f, hf, he⟩
    exact le_antisymm (hd.2 ⟨f, hf, he.symm⟩) (min_bounds μ R s hd).1

/-- The maximal price is forced exactly when *every* valid policy must
distinguish all extensions, and the conditional laws are uniform. -/
theorem min_tight {d : ℝ} (hd : Minimum μ R s d) :
    d = logExtensions μ (Setoid.ker s) ↔
      (∀ x y, s x = s y → μ.w x = μ.w y) ∧
      ∀ f : W → A, (∀ w, R w (f w)) → Setoid.ker s ⊓ Setoid.ker f = ⊥ := by
  constructor
  · intro e
    have all (g : W → A) (hg : ∀ w, R w (g w)) :=
      (count_tight μ (Setoid.ker s) (Setoid.ker g)).mp
        (le_antisymm ((reading_le _ _ _).trans (remaining_le _ _))
          (e.symm.trans_le (hd.2 ⟨g, hg, rfl⟩)))
    obtain ⟨f, hf, _⟩ := hd.1
    exact ⟨(all f hf).2, fun g hg => (all g hg).1⟩
  · rintro ⟨hu, h⟩
    obtain ⟨f, hf, rfl⟩ := hd.1
    exact (count_tight _ _ _).mpr ⟨h f hf, hu⟩

/-- Achieving full residual Shannon cost depends only on the task and
the support. A shared admissible answer lets a policy merge a pair. -/
theorem min_full {d : ℝ} (hd : Minimum μ R s d) :
    d = μ.cond (Setoid.ker s) ⊥ ↔
      ∀ x y, s x = s y → ∀ a, R x a → R y a → x = y := by
  constructor
  · intro he x y hs a hx hy
    obtain ⟨f, hf, _⟩ := hd.1
    let g (w : W) := if R w a then a else f w
    have hg (w : W) : R w (g w) := by
      unfold g
      split
      · assumption
      · exact hf w
    have hb : Setoid.ker s ⊓ Setoid.ker g = ⊥ :=
      (reading_eq_iff μ _ _).mp (le_antisymm (reading_le _ _ _)
        (he.symm.trans_le (hd.2 ⟨g, hg, rfl⟩)))
    have e : (Setoid.ker s ⊓ Setoid.ker g).r x y :=
      ⟨hs, Setoid.ker_def.mpr (by simp [g, hx, hy])⟩
    rw [hb] at e
    exact e
  · intro h
    obtain ⟨f, hf, rfl⟩ := hd.1
    apply (reading_eq_iff _ _ _).mpr
    refine le_antisymm ?_ bot_le
    intro x y e
    have he : f x = f y := e.2
    exact h x y e.1 (f x) (hf x) (he.symm ▸ hf y)

/-- All pairs in the triangle share a safe action. No one action works
on the triple. Every positive law gives a strictly intermediate cost. -/
theorem triangle (p : Law (Fin 3)) :
    (∀ i j : Fin 3, ∃ a : Fin 3, a ≠ i ∧ a ≠ j) ∧
    ∃ d, Minimum p (fun i a : Fin 3 => a ≠ i) (fun _ => ()) d ∧
      0 < d ∧ d < p.H ⊥ := by
  let r := fun i a : Fin 3 => a ≠ i
  let s := fun _ : Fin 3 => ()
  have pairs : ∀ i j : Fin 3, ∃ a : Fin 3, a ≠ i ∧ a ≠ j := by decide
  obtain ⟨d, hd⟩ := minimum_exists p r s (fun i => by
    obtain ⟨a, ha, _⟩ := pairs i i
    exact ⟨a, ha⟩)
  have hb := min_bounds p r s hd
  have h₀ : d ≠ 0 := by
    intro he
    obtain ⟨a, ha⟩ := face_iff.mp (((min_zero p r s hd).mp he) 0)
    exact ha a (show s 0 = s a from rfl) rfl
  have h₁ : d ≠ p.cond (Setoid.ker s) ⊥ := by
    intro he
    have bad := (min_full p r s hd).mp he 0 1 rfl 2 (by decide) (by decide)
    exact (by decide : (0 : Fin 3) ≠ 1) bad
  have htop : Setoid.ker s = ⊤ :=
    le_antisymm le_top (fun _ _ _ => show () = () from rfl)
  have e := p.chain_rule (Setoid.ker s) ⊥
  rw [inf_bot_eq, htop, p.H_top, zero_add] at e
  refine ⟨pairs, d, hd, lt_of_le_of_ne hb.1 (Ne.symm h₀), ?_⟩
  have hlt := lt_of_le_of_ne hb.2.1 h₁
  rwa [e, ← htop]

end STE.Operational.Extensions
