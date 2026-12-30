import Ste.Operational.Literature.R21.Marginal
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Finite prefix laws

A process is specified here by compatible probability laws on finite words.
Its support at each length consists of the words with strictly positive mass.
-/

namespace STE.Operational.Shannon

open Finset

/-- A word of length `n` on alphabet `A`. -/
abbrev Word (A : Type*) (n : ℕ) := Fin n → A

variable {A : Type*}

def wordPrefix {m n : ℕ} (h : m ≤ n) (w : Word A n) : Word A m :=
  fun i => w (Fin.castLE h i)

@[simp] theorem wordPrefix_self (n : ℕ) :
    (wordPrefix (A := A) (Nat.le_refl n)) = id := rfl

theorem wordPrefix_comp {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (wordPrefix (A := A) hkm) ∘ wordPrefix hmn = wordPrefix (hkm.trans hmn) := rfl

theorem wordPrefix_succ {n : ℕ} (w : Word A (n + 1)) :
    wordPrefix (Nat.le_succ n) w = Fin.init w := rfl

/-- One-step compatibility of the laws on all finite words, including length zero. -/
structure PrefixLaw (A : Type*) [Fintype A] [DecidableEq A] where
  law : ∀ n, R21.Law (Word A n)
  step : ∀ n, (law (n + 1)).push (wordPrefix (Nat.le_succ n)) = law n

namespace PrefixLaw

variable [Fintype A] [DecidableEq A] (p : PrefixLaw A)

/-- The words with strictly positive probability at a given length. -/
def support (n : ℕ) : Set (Word A n) := {w | 0 < (p.law n).w w}

theorem push_prefix {m n : ℕ} (h : m ≤ n) :
    (p.law n).push (wordPrefix h) = p.law m := by
  induction h with
  | refl => rw [wordPrefix_self, R21.Law.push_id]
  | @step n h ih =>
    rw [← wordPrefix_comp h (Nat.le_succ n), ← R21.Law.push_comp, p.step, ih]

theorem prefix_mass {m n : ℕ} (h : m ≤ n) (u : Word A m) :
    (p.law m).w u = ∑ w : Word A n, if wordPrefix h w = u then (p.law n).w w else 0 :=
  congrArg (fun q : R21.Law (Word A m) => q.w u) (p.push_prefix h).symm

/-- The mass of a prefix is the sum over its one-letter extensions. -/
theorem step_mass {n : ℕ} (u : Word A n) :
    (p.law n).w u = ∑ a : A, (p.law (n + 1)).w (Fin.snoc u a) := by
  rw [p.prefix_mass (Nat.le_succ n), ← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1) => A)),
    Fintype.sum_prod_type]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, wordPrefix_succ, Fin.init_snoc]
  apply sum_congr rfl
  intro a _
  exact (sum_ite_eq' univ u (fun v => (p.law (n + 1)).w (Fin.snoc v a))).trans (if_pos (mem_univ _))

theorem mem_support_iff_extension {m n : ℕ} (h : m ≤ n) (u : Word A m) :
    u ∈ p.support m ↔ ∃ w ∈ p.support n, wordPrefix h w = u := by
  change 0 < (p.law m).w u ↔ ∃ w, 0 < (p.law n).w w ∧ wordPrefix h w = u
  rw [p.prefix_mass h]
  constructor
  · intro hp
    by_contra hn
    have hz : (∑ w : Word A n, if wordPrefix h w = u then (p.law n).w w else 0) = 0 := by
      apply sum_eq_zero
      intro w _
      split
      · rename_i hw
        exact le_antisymm (le_of_not_gt fun hpos => hn ⟨w, hpos, hw⟩) ((p.law n).nonneg w)
      · rfl
    exact hp.ne' hz
  · rintro ⟨w, hw, he⟩
    apply sum_pos'
    · intro x _
      split
      · exact (p.law n).nonneg x
      · exact le_rfl
    · exact ⟨w, mem_univ _, by simpa [he] using hw⟩

/-- Restricting the positive support gives exactly the positive support of the marginal. -/
theorem prefix_support {m n : ℕ} (h : m ≤ n) :
    wordPrefix h '' p.support n = p.support m := by
  ext u
  exact (p.mem_support_iff_extension h u).symm

theorem mem_support_iff_snoc {n : ℕ} (u : Word A n) :
    u ∈ p.support n ↔ ∃ a : A, Fin.snoc u a ∈ p.support (n + 1) := by
  rw [p.mem_support_iff_extension (Nat.le_succ n)]
  constructor
  · rintro ⟨w, hw, he⟩
    rw [wordPrefix_succ] at he
    exact ⟨w (Fin.last n), by rwa [← he, Fin.snoc_init_self]⟩
  · rintro ⟨a, ha⟩
    exact ⟨Fin.snoc u a, ha, by rw [wordPrefix_succ, Fin.init_snoc]⟩

/-- A zero-mass word has only zero-mass one-letter extensions, and conversely. -/
theorem step_mass_zero_iff {n : ℕ} (u : Word A n) :
    (p.law n).w u = 0 ↔ ∀ a : A, (p.law (n + 1)).w (Fin.snoc u a) = 0 := by
  rw [p.step_mass]
  rw [Fintype.sum_eq_zero_iff_of_nonneg (fun a => (p.law (n + 1)).nonneg (Fin.snoc u a)), funext_iff]
  rfl

end PrefixLaw
end STE.Operational.Shannon
