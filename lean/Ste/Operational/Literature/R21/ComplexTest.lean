import Ste.Operational.Literature.R21.EntropyCochain

/-!
# A binary test for the entropy class

A fair two-outcome law has entropy `log 2` in nats. It therefore gives a
nonzero evaluation on any adapted family that contains such a law.
-/

namespace STE.Operational.R21

open Finset

namespace Law

variable {X : Type*} [Fintype X]

/-- The uniform law on a carrier with exactly two outcomes. -/
noncomputable def fairBinaryLaw (hcard : Fintype.card X = 2) : Law X where
  w _ := 1 / 2
  nonneg _ := by norm_num
  total := by simp [hcard, nsmul_eq_mul]

theorem entropy_fair_binary (p : Law X) (hcard : Fintype.card X = 2)
    (hfair : ∀ x, p.w x = 1 / 2) : p.entropy = Real.log 2 := by
  rw [entropy_eq]
  simp only [hfair, sum_const, card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]
  rw [one_div, Real.log_inv]
  ring

end Law

namespace Adapted

universe u v
variable {O : Type u} [PartialOrder O] {I : FiniteStructure.{u, v} O} (Q : Adapted I)

noncomputable local instance entropyTestOutcomeFintype (o : O) : Fintype (I.Outcome o) := by
  letI : Finite (I.Outcome o) := I.outcome_finite o
  exact Fintype.ofFinite _

theorem entropyObserve_fair (a : O) (p : ↥(Q.laws a)) (hcard : Nat.card (I.Outcome a) = 2)
    (hfair : ∀ x, p.val.w x = 1 / 2) :
    Q.entropyObserve (le_refl a) p = Real.log 2 := by
  rw [Q.entropyObserve_self]
  exact Law.entropy_fair_binary p.val (by simpa only [Nat.card_eq_fintype_card] using hcard) hfair

/-- A fair law is available at every binary outcome of the full simplex. -/
theorem full_simplex_fair_binary (a : O) (hcard : Nat.card (I.Outcome a) = 2) :
    ∃ p : ↥((fullSimplex I).laws a), ∀ x, p.val.w x = 1 / 2 :=
  ⟨⟨Law.fairBinaryLaw (by simpa only [Nat.card_eq_fintype_card] using hcard), trivial⟩, fun _ => rfl⟩

/-- A fair binary outcome witnesses a nonzero entropy evaluation. -/
theorem entropy_cochain_nonzero (a : O) (p : ↥(Q.laws a)) (hcard : Nat.card (I.Outcome a) = 2)
    (hfair : ∀ x, p.val.w x = 1 / 2) :
    Q.entropyCochain.eval (le_refl a) p ≠ 0 := by
  change Q.entropyObserve (le_refl a) p ≠ 0
  rw [Q.entropyObserve_fair a p hcard hfair]
  exact (Real.log_pos (by norm_num)).ne'

/-- The entropy cocycle cannot be a degree-one boundary when a fair binary law occurs. -/
theorem entropy_not_boundary (a : O) (p : ↥(Q.laws a)) (hcard : Nat.card (I.Outcome a) = 2)
    (hfair : ∀ x, p.val.w x = 1 / 2) :
    ¬ ∃ g : Q.Cochain0, Q.coboundary0 g = Q.entropyCochain := by
  rintro ⟨g, hg⟩
  have hz : (Q.coboundary0 g).eval (le_refl a) p = 0 := Q.coboundary0_eq_zero g (le_refl a) p
  rw [hg] at hz
  exact Q.entropy_cochain_nonzero a p hcard hfair hz

/-- A fair binary law gives a nonzero class modulo the degree-one boundaries. -/
theorem entropy_class_nonzero (a : O) (p : ↥(Q.laws a)) (hcard : Nat.card (I.Outcome a) = 2)
    (hfair : ∀ x, p.val.w x = 1 / 2) : Q.entropyClass ≠ 0 := by
  intro he
  change Quotient.mk Q.boundarySetoid Q.entropyCocycle =
    Quotient.mk Q.boundarySetoid Q.zeroCocycle at he
  have hrel : Q.BoundaryEquivalent Q.entropyCocycle Q.zeroCocycle := Quotient.exact he
  have hz := (Q.boundaryEquivalent_iff Q.entropyCocycle Q.zeroCocycle).mp hrel (le_refl a) p
  exact Q.entropy_cochain_nonzero a p hcard hfair hz

/-- At a two-outcome object, the full simplex always has a nonzero entropy class. -/
theorem full_simplex_entropy_class_nonzero (a : O) (hcard : Nat.card (I.Outcome a) = 2) :
    (fullSimplex I).entropyClass ≠ 0 := by
  obtain ⟨p, hfair⟩ := full_simplex_fair_binary (I := I) a hcard
  exact (fullSimplex I).entropy_class_nonzero a p hcard hfair

end Adapted

end STE.Operational.R21
