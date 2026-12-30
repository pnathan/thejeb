import Ste.Operational.Literature.R02.Observations
import Mathlib.Tactic.FinCases

/-! Binary tables illustrating independent obstructions to gluing. -/
noncomputable section
namespace STE.Operational.InformationExamples
open STE.Observation STE.PartitionRank STE.Operational.Incidence
open scoped Classical

abbrev World := Fin 2 → Bool
def zero : World := ![false, false]
def one : World := ![false, true]
def two : World := ![true, false]
def three : World := ![true, true]
def diagonal : Set World := {zero, three}
def path : Set World := {zero, one, two}
def square : Set World := Set.univ
def left : Set (Fin 2) := {0}
def right : Set (Fin 2) := {1}

variable (T : Set World)
abbrev P := obs T left
abbrev Q := obs T right

theorem disjoint_scopes : left ∩ right = ∅ := by
  ext i
  fin_cases i <;> simp [left, right]

theorem overlap_top : obs T (left ∩ right) = ⊤ := by
  rw [disjoint_scopes]
  apply Setoid.eq_top_iff.mpr
  intro x y
  exact obs_iff.mpr (by simp)

theorem joint_bot : P T ⊓ Q T = ⊥ := by
  apply Setoid.ext
  intro x y
  change ((P T).r x y ∧ (Q T).r x y) ↔ x = y
  constructor
  · rintro ⟨hx,hy⟩
    apply Subtype.ext
    funext i
    fin_cases i
    · exact obs_iff.mp hx 0 (by simp [left])
    · exact obs_iff.mp hy 1 (by simp [right])
  · rintro rfl
    exact ⟨(P T).refl _, (Q T).refl _⟩

def projLeft : T → Bool := fun x => x.val 0
def projRight : T → Bool := fun x => x.val 1

theorem P_ker : P T = Setoid.ker (projLeft T) := by
  apply Setoid.ext
  intro x y
  rw [obs_iff]
  change (∀ i ∈ left, x.val i = y.val i) ↔ x.val 0 = y.val 0
  simp [left]

theorem Q_ker : Q T = Setoid.ker (projRight T) := by
  apply Setoid.ext
  intro x y
  rw [obs_iff]
  change (∀ i ∈ right, x.val i = y.val i) ↔ x.val 1 = y.val 1
  simp [right]

theorem count_P [Fintype T] (h : Function.Surjective (projLeft T)) : blockCount (P T) = 2 := by
  rw [P_ker]
  exact (Fintype.card_congr (Setoid.quotientKerEquivOfSurjective _ h)).trans (by decide)

theorem count_Q [Fintype T] (h : Function.Surjective (projRight T)) : blockCount (Q T) = 2 := by
  rw [Q_ker]
  exact (Fintype.card_congr (Setoid.quotientKerEquivOfSurjective _ h)).trans (by decide)

theorem zero_ne_one : zero ≠ one := by
  intro h
  have := congrFun h 1
  simp [zero, one] at this

theorem zero_ne_two : zero ≠ two := by
  intro h
  have := congrFun h 0
  simp [zero, two] at this

theorem zero_ne_three : zero ≠ three := by
  intro h
  have := congrFun h 0
  simp [zero, three] at this

theorem one_ne_two : one ≠ two := by
  intro h
  have := congrFun h 0
  simp [one, two] at this

theorem diagonal_card : Nat.card diagonal = 2 := by
  rw [Nat.card_coe_set_eq]
  exact Set.ncard_pair zero_ne_three

theorem path_card : Nat.card path = 3 := by
  rw [Nat.card_coe_set_eq]
  change ({zero, one, two} : Set World).ncard = 3
  rw [Set.ncard_insert_of_notMem (by simp [zero_ne_one, zero_ne_two]), Set.ncard_pair one_ne_two]

theorem square_card : Nat.card square = 4 := by
  rw [Nat.card_coe_set_eq]
  change (Set.univ : Set World).ncard = 4
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun]
  decide

theorem diagonal_onto : Function.Surjective (projLeft diagonal) ∧
    Function.Surjective (projRight diagonal) := by
  constructor <;> intro b <;> cases b
  · exact ⟨⟨zero, by simp [diagonal]⟩, rfl⟩
  · exact ⟨⟨three, by simp [diagonal]⟩, rfl⟩
  · exact ⟨⟨zero, by simp [diagonal]⟩, rfl⟩
  · exact ⟨⟨three, by simp [diagonal]⟩, rfl⟩

theorem path_onto : Function.Surjective (projLeft path) ∧
    Function.Surjective (projRight path) := by
  constructor <;> intro b <;> cases b
  · exact ⟨⟨zero, by simp [path]⟩, rfl⟩
  · exact ⟨⟨two, by simp [path]⟩, rfl⟩
  · exact ⟨⟨zero, by simp [path]⟩, rfl⟩
  · exact ⟨⟨one, by simp [path]⟩, rfl⟩

theorem square_onto : Function.Surjective (projLeft square) ∧
    Function.Surjective (projRight square) := by
  constructor <;> intro b <;> cases b
  · exact ⟨⟨zero, by simp [square]⟩, rfl⟩
  · exact ⟨⟨two, by simp [square]⟩, rfl⟩
  · exact ⟨⟨zero, by simp [square]⟩, rfl⟩
  · exact ⟨⟨one, by simp [square]⟩, rfl⟩

theorem diagonal_common : P diagonal ⊔ Q diagonal = ⊥ := by
  have hpq : P diagonal = Q diagonal := by
    rw [P_ker, Q_ker]
    apply Setoid.ext
    intro ⟨x,hx⟩ ⟨y,hy⟩
    simp only [diagonal, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [Setoid.ker_def, projLeft, projRight, zero, three]
  rw [← hpq, sup_idem, ← joint_bot diagonal, hpq, inf_idem]

theorem path_common : P path ⊔ Q path = ⊤ := by
  apply Setoid.eq_top_iff.mpr
  let z : path := ⟨zero, by simp [path]⟩
  have h (x : path) : (P path ⊔ Q path).r z x := by
    rcases x with ⟨x,hx⟩
    simp only [path, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact (P path ⊔ Q path).refl _
    · apply (show P path ≤ P path ⊔ Q path from le_sup_left)
      rw [P_ker]
      rfl
    · apply (show Q path ≤ P path ⊔ Q path from le_sup_right)
      rw [Q_ker]
      rfl
  intro x y
  exact (P path ⊔ Q path).trans' ((P path ⊔ Q path).symm' (h x)) (h y)

theorem square_common : P square ⊔ Q square = ⊤ := by
  rw [P_ker, Q_ker]
  apply STE.Operational.Shannon.common_trivial
  intro ⟨a,b⟩
  let w : World := ![a,b]
  exact ⟨⟨w, by simp [square]⟩, rfl⟩

theorem diagonal_counts : blockCount (P diagonal) = 2 ∧ blockCount (Q diagonal) = 2 ∧
    blockCount (P diagonal ⊓ Q diagonal) = 2 ∧ blockCount (P diagonal ⊔ Q diagonal) = 2 := by
  classical
  refine ⟨count_P diagonal diagonal_onto.1, count_Q diagonal diagonal_onto.2, ?_, ?_⟩
  · rw [joint_bot, blockCount_bot, ← Nat.card_eq_fintype_card]
    exact diagonal_card
  · rw [diagonal_common, blockCount_bot, ← Nat.card_eq_fintype_card]
    exact diagonal_card

theorem path_counts : blockCount (P path) = 2 ∧ blockCount (Q path) = 2 ∧
    blockCount (P path ⊓ Q path) = 3 ∧ blockCount (P path ⊔ Q path) = 1 := by
  classical
  letI : Nonempty path := ⟨⟨zero, by simp [path]⟩⟩
  refine ⟨count_P path path_onto.1, count_Q path path_onto.2, ?_, ?_⟩
  · rw [joint_bot, blockCount_bot, ← Nat.card_eq_fintype_card]
    exact path_card
  · rw [path_common, blockCount_top]

theorem square_counts : blockCount (P square) = 2 ∧ blockCount (Q square) = 2 ∧
    blockCount (P square ⊓ Q square) = 4 ∧ blockCount (P square ⊔ Q square) = 1 := by
  classical
  letI : Nonempty square := ⟨⟨zero, by simp [square]⟩⟩
  refine ⟨count_P square square_onto.1, count_Q square square_onto.2, ?_, ?_⟩
  · rw [joint_bot, blockCount_bot, ← Nat.card_eq_fintype_card]
    exact square_card
  · rw [square_common, blockCount_top]

theorem diagonal_H1 : Module.finrank ℚ (H1 (P diagonal) (Q diagonal)) = 0 := by
  have h := dimension_balance (P diagonal) (Q diagonal)
  obtain ⟨a,b,c,d⟩ := diagonal_counts
  omega

theorem path_H1 : Module.finrank ℚ (H1 (P path) (Q path)) = 0 := by
  have h := dimension_balance (P path) (Q path)
  obtain ⟨a,b,c,d⟩ := path_counts
  omega

theorem square_H1 : Module.finrank ℚ (H1 (P square) (Q square)) = 1 := by
  have h := dimension_balance (P square) (Q square)
  obtain ⟨a,b,c,d⟩ := square_counts
  omega

theorem diagonal_failure : Module.finrank ℚ (H1 (P diagonal) (Q diagonal)) = 0 ∧
    ¬ PairGlues diagonal left right := by
  refine ⟨diagonal_H1, ?_⟩
  intro h
  have he := ((STE.Operational.Incidence.glue_support diagonal left right).mp h).1
  rw [diagonal_common, overlap_top] at he
  have hr := Setoid.eq_top_iff.mp he
    (⟨zero, by simp [diagonal]⟩ : diagonal) ⟨three, by simp [diagonal]⟩
  have := congrFun (congrArg Subtype.val hr) 0
  simp [zero, three] at this

theorem path_failure : Module.finrank ℚ (H1 (P path) (Q path)) = 0 ∧
    P path ⊔ Q path = obs path (left ∩ right) ∧ ¬ PairGlues path left right := by
  refine ⟨path_H1, by rw [path_common, overlap_top], ?_⟩
  intro hg
  have hs := (pairGlues_iff_step path left right).mp hg
    ⟨two, by simp [path]⟩ ⟨one, by simp [path]⟩ (by rw [overlap_top]; trivial)
  obtain ⟨⟨z,hz⟩,hp,hq⟩ := hs
  have hp' := obs_iff.mp hp 0 (by simp [left])
  have hq' := obs_iff.mp hq 1 (by simp [right])
  simp only [path, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl <;> simp [zero, one, two] at hp' hq'

theorem square_success : Module.finrank ℚ (H1 (P square) (Q square)) = 1 ∧
    PairGlues square left right := by
  refine ⟨square_H1, (pairGlues_iff_step square left right).mpr ?_⟩
  intro x y _
  let z : World := ![x.val 0, y.val 1]
  refine ⟨⟨z, by simp [square]⟩, ?_, ?_⟩
  · apply obs_iff.mpr
    intro i hi
    have : i = 0 := by simpa [left] using hi
    subst i
    rfl
  · apply obs_iff.mpr
    intro i hi
    have : i = 1 := by simpa [right] using hi
    subst i
    rfl

def sq0 : square := ⟨zero, by simp [square]⟩
def sq1 : square := ⟨one, by simp [square]⟩
def sq2 : square := ⟨two, by simp [square]⟩
def sq3 : square := ⟨three, by simp [square]⟩
def edge (x : square) : Edge (P square) (Q square) := Quotient.mk _ x

def alternating (z : Edge (P square) (Q square) → ℚ) : ℚ :=
  z (edge sq0) - z (edge sq1) - z (edge sq2) + z (edge sq3)

theorem square_invariant {z : Edge (P square) (Q square) → ℚ}
    (hz : AdditiveOnSupport (P square) (Q square) z) : alternating z = 0 := by
  obtain ⟨u,v,h⟩ := hz
  have h0 := h sq0
  have h1 := h sq1
  have h2 := h sq2
  have h3 := h sq3
  have p01 : Quotient.mk (P square) sq0 = Quotient.mk (P square) sq1 := by
    apply Quotient.sound
    apply obs_iff.mpr
    intro i hi
    have : i = 0 := by simpa [left] using hi
    subst i
    rfl
  have p23 : Quotient.mk (P square) sq2 = Quotient.mk (P square) sq3 := by
    apply Quotient.sound
    apply obs_iff.mpr
    intro i hi
    have : i = 0 := by simpa [left] using hi
    subst i
    rfl
  have q02 : Quotient.mk (Q square) sq0 = Quotient.mk (Q square) sq2 := by
    apply Quotient.sound
    apply obs_iff.mpr
    intro i hi
    have : i = 1 := by simpa [right] using hi
    subst i
    rfl
  have q13 : Quotient.mk (Q square) sq1 = Quotient.mk (Q square) sq3 := by
    apply Quotient.sound
    apply obs_iff.mpr
    intro i hi
    have : i = 1 := by simpa [right] using hi
    subst i
    rfl
  change z (edge sq0) = _ at h0
  change z (edge sq1) = _ at h1
  change z (edge sq2) = _ at h2
  change z (edge sq3) = _ at h3
  rw [p01] at h0
  rw [p23] at h2
  rw [q02] at h0
  rw [q13] at h1
  unfold alternating
  linarith

def indicator (e : Edge (P square) (Q square)) : ℚ := if e = edge sq3 then 1 else 0

theorem edge_ne_three (x : square) (h : x.val 0 = false ∨ x.val 1 = false) :
    edge x ≠ edge sq3 := by
  intro he
  have hr : (P square ⊓ Q square).r x sq3 := Quotient.exact he
  obtain ⟨hp,hq⟩ := Setoid.inf_iff_and.mp hr
  rcases h with h0 | h1
  · have := obs_iff.mp hp 0 (by simp [left])
    simp [sq3, three, h0] at this
  · have := obs_iff.mp hq 1 (by simp [right])
    simp [sq3, three, h1] at this

theorem indicator_alternating : alternating indicator = 1 := by
  have h0 : edge sq0 ≠ edge sq3 := edge_ne_three sq0 (Or.inl rfl)
  have h1 : edge sq1 ≠ edge sq3 := edge_ne_three sq1 (Or.inl rfl)
  have h2 : edge sq2 ≠ edge sq3 := edge_ne_three sq2 (Or.inr rfl)
  simp [alternating, indicator, h0, h1, h2]

theorem square_class : (Submodule.Quotient.mk indicator : H1 (P square) (Q square)) ≠ 0 := by
  intro h
  have hz : AdditiveOnSupport (P square) (Q square) indicator := by
    obtain ⟨f, hf⟩ := (Submodule.Quotient.mk_eq_zero _).mp h
    exact hf ▸ boundary_additive (P square) (Q square) f
  have := square_invariant hz
  rw [indicator_alternating] at this
  norm_num at this

section Duplicate
variable {X : Type*} (R S : Setoid X)

def duplicated : Setoid (X × Bool) := Setoid.comap Prod.fst R

def duplicateQuotient : Quotient (duplicated R) ≃ Quotient R where
  toFun := Quotient.map Prod.fst (fun _ _ h => h)
  invFun := Quotient.map (fun x => (x, false)) (fun _ _ h => h)
  left_inv := by
    intro q
    induction q using Quotient.ind with | _ x =>
    apply Quotient.sound
    exact R.refl _
  right_inv := by
    intro q
    induction q using Quotient.ind with | _ x => rfl

theorem duplicate_inf : duplicated (R ⊓ S) = duplicated R ⊓ duplicated S := by
  apply Setoid.ext
  intro x y
  rfl

theorem duplicate_sup : duplicated (R ⊔ S) = duplicated R ⊔ duplicated S := by
  apply le_antisymm
  · let D := duplicated R ⊔ duplicated S
    have h : R ⊔ S ≤ Setoid.comap (fun x : X => (x, false)) D :=
      sup_le (fun _ _ hr => (show duplicated R ≤ D from le_sup_left) hr)
        (fun _ _ hs => (show duplicated S ≤ D from le_sup_right) hs)
    intro x y hxy
    have hx : D.r x (x.1, false) := (show duplicated R ≤ D from le_sup_left) (R.refl _)
    have hy : D.r (y.1, false) y := (show duplicated R ≤ D from le_sup_left) (R.refl _)
    exact D.trans' hx (D.trans' (h hxy) hy)
  · exact sup_le (fun _ _ h => (show R ≤ R ⊔ S from le_sup_left) h)
      (fun _ _ h => (show S ≤ R ⊔ S from le_sup_right) h)

theorem duplicate_rank [Fintype X] :
    Module.finrank ℚ (H1 (duplicated R) (duplicated S)) = Module.finrank ℚ (H1 R S) := by
  have count (T : Setoid X) : blockCount (duplicated T) = blockCount T :=
    Fintype.card_congr (duplicateQuotient T)
  have h := dimension_balance (duplicated R) (duplicated S)
  have k := dimension_balance R S
  rw [← duplicate_inf, ← duplicate_sup, count, count, count, count] at h
  omega

end Duplicate
end STE.Operational.InformationExamples
