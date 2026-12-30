import Ste.Operational.InformationCohomology

/-!
# Deterministic interpretation of Shannon's information lattice

R02, uploaded reprint pp. 180–183. Work with functions on a fixed space of
worlds. Recovery here is exact on the observed image. No probability law,
process equivalence, memory bound, or rate assertion is implicit.
-/

namespace STE.Operational.Shannon

open STE.PartitionRank STE.Operational.Incidence

variable {Ω A B : Type*}

/-- Reading g is an abstraction of f if it can be recovered on realized f-values. -/
def Abstracts (f : Ω → A) (g : Ω → B) : Prop :=
  ∃ h : Set.range f → B, ∀ w, h (Set.rangeFactorization f w) = g w

theorem abstracts_iff (f : Ω → A) (g : Ω → B) :
    Abstracts f g ↔ Setoid.ker f ≤ Setoid.ker g := by
  constructor
  · rintro ⟨h, hh⟩ u v huv
    exact (hh u).symm.trans ((congrArg h (Subtype.ext (Setoid.ker_def.mp huv))).trans (hh v))
  · intro h
    let lift : Quotient (Setoid.ker f) → B :=
      Quotient.lift g (fun _ _ huv => Setoid.ker_def.mp (h huv))
    let e := Setoid.quotientKerEquivRange f
    refine ⟨lift ∘ e.symm, fun w => ?_⟩
    change lift (e.symm (e (Quotient.mk _ w))) = g w
    rw [e.symm_apply_apply]
    rfl

theorem reversible_iff (f : Ω → A) (g : Ω → B) :
    Abstracts f g ∧ Abstracts g f ↔ Setoid.ker f = Setoid.ker g := by
  rw [abstracts_iff, abstracts_iff, le_antisymm_iff]

/-- Shannon's sum is the ordered-pair reading. -/
theorem pair_kernel (f : Ω → A) (g : Ω → B) :
    Setoid.ker (fun w => (f w, g w)) = Setoid.ker f ⊓ Setoid.ker g := by
  apply Setoid.ext
  intro u v
  simp only [Setoid.ker_def, Setoid.inf_iff_and, Prod.mk.injEq]

theorem sum_universal {C : Type*} (f : Ω → A) (g : Ω → B) (k : Ω → C) :
    Abstracts k (fun w => (f w, g w)) ↔ Abstracts k f ∧ Abstracts k g := by
  simp only [abstracts_iff, pair_kernel, le_inf_iff]

/-- Shannon's product is the most informative common abstraction. -/
theorem product_universal {C : Type*} (f : Ω → A) (g : Ω → B) (k : Ω → C) :
    Abstracts (Quotient.mk (Setoid.ker f ⊔ Setoid.ker g)) k ↔
      Abstracts f k ∧ Abstracts g k := by
  have he : ∀ P : Setoid Ω, Setoid.ker (Quotient.mk P) = P :=
    fun _ => Setoid.ext (fun _ _ => ⟨Quotient.exact, Quotient.sound⟩)
  rw [abstracts_iff, he, sup_le_iff, abstracts_iff, abstracts_iff]

/-- When every pair occurs, only the trivial common label survives. -/
theorem common_trivial (f : Ω → A) (g : Ω → B)
    (h : Function.Surjective (fun w => (f w, g w))) :
    Setoid.ker f ⊔ Setoid.ker g = ⊤ := by
  apply Setoid.eq_top_iff.mpr
  intro u v
  obtain ⟨w, hw⟩ := h (f u, g v)
  exact Observation.step_le_sup _ _ ⟨w, (congrArg Prod.fst hw).symm, congrArg Prod.snd hw⟩

namespace Fig2

abbrev World := Bool × Bool

def x (w : World) : Bool := w.1
def y (w : World) : Bool := w.2
def z (w : World) : Bool := w.1 ^^ w.2

/-- A pair realizes every bit pair exactly once. -/
def CompletePair (f g : World → Bool) : Prop :=
  Function.Bijective fun w => (f w, g w)

theorem xy : CompletePair x y := Function.bijective_id
theorem xz : CompletePair x z := by
  have h : Function.Involutive (fun w => (x w, z w)) := by
    rintro ⟨a,b⟩
    cases a <;> cases b <;> rfl
  exact h.bijective

theorem zy : CompletePair z y := by
  have h : Function.Involutive (fun w => (z w, y w)) := by
    rintro ⟨a,b⟩
    cases a <;> cases b <;> rfl
  exact h.bijective

theorem pair_laws {f g : World → Bool} (h : CompletePair f g) :
    Setoid.ker f ⊓ Setoid.ker g = ⊥ ∧ Setoid.ker f ⊔ Setoid.ker g = ⊤ :=
  ⟨by rw [← pair_kernel, Setoid.ker_eq_bot_iff]; exact h.1, common_trivial f g h.2⟩

/-- Each pair carries all information. Each pair has trivial common information. -/
theorem nondistributive :
    Setoid.ker z ⊔ (Setoid.ker x ⊓ Setoid.ker y) ≠
      (Setoid.ker z ⊔ Setoid.ker x) ⊓ (Setoid.ker z ⊔ Setoid.ker y) := by
  rw [(pair_laws xy).1, sup_bot_eq, sup_comm (Setoid.ker z) (Setoid.ker x),
    (pair_laws xz).2, (pair_laws zy).2, inf_top_eq]
  intro h
  have bad := Setoid.eq_top_iff.mp h (false,false) (false,true)
  exact Bool.false_ne_true bad

/-- Incidence cohomology of any such pair, independent of its choice of coordinates. -/
theorem pair_H1 {f g : World → Bool} (h : CompletePair f g) :
    Module.finrank ℚ (H1 (Setoid.ker f) (Setoid.ker g)) = 1 := by
  classical
  have count (k : World → Bool) (hk : Function.Surjective k) :
      blockCount (Setoid.ker k) = 2 :=
    (Fintype.card_congr (Setoid.quotientKerEquivOfSurjective k hk)).trans (by decide)
  have hf : Function.Surjective f := fun a => by
    obtain ⟨w, hw⟩ := h.2 (a, false)
    exact ⟨w, congrArg Prod.fst hw⟩
  have hg : Function.Surjective g := fun b => by
    obtain ⟨w, hw⟩ := h.2 (false, b)
    exact ⟨w, congrArg Prod.snd hw⟩
  rw [H1_rankSlack, rankSlack_eq_blockCount, (pair_laws h).1, (pair_laws h).2,
    count f hf, count g hg, blockCount_top, blockCount_bot]
  decide

/-- The three pair projections allow 00, 01, 01 respectively, but their
compatible singleton values have no simultaneous witness. -/
theorem missing_triple :
    (∃ w, x w = false ∧ y w = false) ∧ (∃ w, x w = false ∧ z w = true) ∧
    (∃ w, y w = false ∧ z w = true) ∧ ¬ ∃ w, x w = false ∧ y w = false ∧ z w = true := by
  refine ⟨⟨(false,false), rfl, rfl⟩, ⟨(false,true), rfl, rfl⟩, ⟨(true,false), rfl, rfl⟩, ?_⟩
  rintro ⟨⟨a,b⟩, ha, hb, hz⟩
  change a = false at ha
  change b = false at hb
  subst a b
  exact Bool.false_ne_true hz

end Fig2
end STE.Operational.Shannon
