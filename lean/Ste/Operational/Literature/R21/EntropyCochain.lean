import Ste.Operational.Literature.R21.Complex
import Ste.Operational.Literature.R21.Entropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Shannon entropy as a natural observable

Vigneaux v4, Eq. (17), §4.5 and Proposition 4.5.3, Eq. (57) at α = 1.
Injective relabeling removes the unused cells of the product outcome type.
The finite chain rule applies on the actual joint carrier.
-/

noncomputable section

namespace STE.Operational.R21

open Finset
open scoped Classical

namespace Law

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem measurable_entropy : Measurable (entropy : Law X → ℝ) := by
  unfold entropy
  apply Finset.measurable_sum
  intro x _
  have ht : entropyTerm = Real.negMulLog := by
    funext r
    rw [entropyTerm_eq, Real.negMulLog, neg_mul]
  rw [ht]
  exact Real.continuous_negMulLog.measurable.comp (measurable_weight x)

/-- Adding unused output cells by an injective relabeling preserves entropy. -/
theorem entropy_push_injective [DecidableEq Y] (p : Law X) (f : X → Y)
    (hf : Function.Injective f) : (p.push f).entropy = p.entropy := by
  have h (x : X) : (p.push f).w (f x) = p.w x := by
    change (∑ y, if f y = f x then p.w y else 0) = _
    rw [sum_eq_single x]
    · simp
    · intro y _ hy
      exact if_neg (fun he => hy (hf he))
    · simp
  rw [push_entropy_eq, entropy_eq]
  simp only [h]

/-- The conditional term in (57) is the R02 conditional entropy on a positive law. -/
theorem reading_conditioning_eq {Ω : Type*} [Fintype Ω] (p : Shannon.Law Ω)
    (P Q : Setoid Ω) :
    act (Quotient.mk P) (fun q => (q.push (Quotient.mk Q)).entropy) (ofShannon p) =
      p.cond P Q := by
  have h := finite_reading_chain (ofShannon p) (Quotient.mk P) (Quotient.mk Q)
  have hk (S : Setoid Ω) : Setoid.ker (Quotient.mk S) = S :=
    Setoid.ext fun _ _ => ⟨Quotient.exact, Quotient.sound⟩
  rw [entropy_push_ofShannon, entropy_push_ofShannon, Shannon.pair_kernel, hk, hk] at h
  linarith only [h, p.chain_rule P Q]

/-- The three terms of (17) specialize to the R02 degree-one expression. -/
theorem reading_degree_one_eq {Ω : Type*} [Fintype Ω] (p : Shannon.Law Ω)
    (P Q : Setoid Ω) :
    act (Quotient.mk P) (fun q => (q.push (Quotient.mk Q)).entropy) (ofShannon p) -
      ((ofShannon p).push (fun x => (Quotient.mk P x, Quotient.mk Q x))).entropy +
      ((ofShannon p).push (Quotient.mk P)).entropy =
    p.cond P Q - p.H (P ⊓ Q) + p.H P := by
  have hk (S : Setoid Ω) : Setoid.ker (Quotient.mk S) = S :=
    Setoid.ext fun _ _ => ⟨Quotient.exact, Quotient.sound⟩
  rw [reading_conditioning_eq, entropy_push_ofShannon, entropy_push_ofShannon,
    Shannon.pair_kernel, hk, hk]

end Law

namespace Adapted

universe u v
variable {O : Type u} [PartialOrder O] {I : FiniteStructure.{u, v} O} (Q : Adapted I)

local instance entropyOutcomeFintype (o : O) : Fintype (I.Outcome o) := by
  letI : Finite (I.Outcome o) := I.outcome_finite o
  exact Fintype.ofFinite _

local instance entropyOutcomeDecidableEq (o : O) : DecidableEq (I.Outcome o) := Classical.decEq _

/-- Entropy of an observable, evaluated by marginalizing any refining law. -/
def entropyObserve {a b : O} (h : a ≤ b) (p : ↥(Q.laws a)) : ℝ :=
  (Q.marginal h p).val.entropy

theorem entropyObserve_measurable {a b : O} (h : a ≤ b) :
    Measurable (Q.entropyObserve h) :=
  Law.measurable_entropy.comp ((Law.measurable_push (I.project h)).comp measurable_subtype_coe)

theorem entropyObserve_natural {a b c : O} (hab : a ≤ b) (hbc : b ≤ c) (p : ↥(Q.laws a)) :
    Q.entropyObserve hbc (Q.marginal hab p) = Q.entropyObserve (hab.trans hbc) p := by
  unfold entropyObserve marginal
  exact congrArg Law.entropy (marginal_composition I hab hbc p.val)

theorem entropyObserve_self (a : O) (p : ↥(Q.laws a)) :
    Q.entropyObserve (le_refl a) p = p.val.entropy := by
  unfold entropyObserve marginal
  exact congrArg Law.entropy (marginal_identity I a p.val)

/-- Chain rule for a product of two observables compatible over the base. -/
theorem entropy_product {a b c m : O} (hab : a ≤ b) (hac : a ≤ c) (hm : IsProduct m b c)
    (p : ↥(Q.laws a)) :
    Q.entropyObserve (hm.2.2 a hab hac) p =
      Q.entropyObserve hab p + Q.action hab (Q.entropyObserve hac) p := by
  let ham := hm.2.2 a hab hac
  let e (x : I.Outcome m) := (I.project hm.1 x, I.project hm.2.1 x)
  have hfactor : (fun x => (I.project hab x, I.project hac x)) = e ∘ I.project ham :=
    funext fun x => Prod.ext (I.project_comp ham hm.1 x).symm (I.project_comp ham hm.2.1 x).symm
  have hc := Law.finite_reading_chain p.val (I.project hab) (I.project hac)
  rw [hfactor, ← Law.push_comp, Law.entropy_push_injective _ _ (I.product_injective hm)] at hc
  have ha : Law.act (I.project hab) (fun q => (q.push (I.project hac)).entropy) p.val =
      Q.action hab (Q.entropyObserve hac) p :=
    Q.action_agrees hab (l := fun q => (q.push (I.project hac)).entropy) (fun _ => rfl) p
  rw [ha] at hc
  exact hc

/-- The measurable natural degree-one cochain of Shannon entropy. -/
def entropyCochain : Q.Cochain1 where
  eval := fun {_ _} h => Q.entropyObserve h
  measurable_eval := fun {_ _} h => Q.entropyObserve_measurable h
  locality := fun {_ _ _} hda hab p => (Q.entropyObserve_natural hda hab p).symm

/-- The finite Shannon chain rule is precisely the degree-one cocycle equation. -/
theorem entropy_cocycle : Q.IsZeroCochain2 (Q.coboundary1 Q.entropyCochain) := by
  intro a b c m hab hac hm p
  change Q.action hab (Q.entropyObserve hac) p - Q.entropyObserve (hm.2.2 a hab hac) p +
    Q.entropyObserve hab p = 0
  linarith only [Q.entropy_product hab hac hm p]

/-- Degree-one cocycles in the finite measurable complex. -/
abbrev Cocycle1 := {f : Q.Cochain1 // Q.IsZeroCochain2 (Q.coboundary1 f)}

private def zeroCochain0 : Q.Cochain0 where
  eval _ _ := 0
  measurable_eval _ := measurable_const
  locality _ _ := rfl

/-- Two cocycles represent the same class if their difference is a boundary. -/
def BoundaryEquivalent (z z' : Q.Cocycle1) : Prop :=
  ∃ f : Q.Cochain0, ∀ {a b : O} (h : a ≤ b) (p : ↥(Q.laws a)),
    z.val.eval h p - z'.val.eval h p = (Q.coboundary0 f).eval h p

theorem boundaryEquivalent_iff (z z' : Q.Cocycle1) :
    Q.BoundaryEquivalent z z' ↔
      ∀ {a b : O} (h : a ≤ b) (p : ↥(Q.laws a)), z.val.eval h p = z'.val.eval h p := by
  constructor
  · rintro ⟨f, he⟩ a b h p
    have hz : (Q.coboundary0 f).eval h p = 0 := Q.coboundary0_eq_zero f h p
    exact sub_eq_zero.mp ((he h p).trans hz)
  · intro he
    refine ⟨Q.zeroCochain0, fun {_ _} h p => ?_⟩
    have hz : (Q.coboundary0 Q.zeroCochain0).eval h p = 0 :=
      Q.coboundary0_eq_zero Q.zeroCochain0 h p
    rw [he h p, sub_self, hz]

def boundarySetoid : Setoid Q.Cocycle1 where
  r := Q.BoundaryEquivalent
  iseqv :=
    ⟨fun z => (Q.boundaryEquivalent_iff z z).mpr (fun {_ _} _ _ => rfl),
      fun h => (Q.boundaryEquivalent_iff _ _).mpr (fun {_ _} hab p =>
        ((Q.boundaryEquivalent_iff _ _).mp h hab p).symm),
      fun h₁ h₂ => (Q.boundaryEquivalent_iff _ _).mpr (fun {_ _} hab p =>
        ((Q.boundaryEquivalent_iff _ _).mp h₁ hab p).trans
          ((Q.boundaryEquivalent_iff _ _).mp h₂ hab p))⟩

/-- Degree-one cocycles modulo degree-one boundaries at α = 1. -/
abbrev FirstCohomology := Quotient Q.boundarySetoid

/-- The cocycle with zero evaluation on every observation. -/
def zeroCocycle : Q.Cocycle1 := by
  let z : Q.Cochain1 := {
    eval := fun {_ _} _ _ => 0
    measurable_eval := fun {_ _} _ => measurable_const
    locality := fun {_ _ _} _ _ _ => rfl
  }
  refine ⟨z, ?_⟩
  intro a b c m hab hac hm p
  change Q.action hab (fun _ => 0) p - 0 + 0 = 0
  rw [Q.action_const, sub_zero, add_zero]

instance : Zero Q.FirstCohomology := ⟨Quotient.mk _ Q.zeroCocycle⟩

def entropyCocycle : Q.Cocycle1 := ⟨Q.entropyCochain, Q.entropy_cocycle⟩

/-- The class represented by the Shannon entropy cochain. -/
def entropyClass : Q.FirstCohomology := Quotient.mk _ Q.entropyCocycle

end Adapted
end STE.Operational.R21
