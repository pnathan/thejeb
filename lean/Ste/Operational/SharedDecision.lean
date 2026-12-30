import Ste.Operational.Literature.R47.Sufficiency

/-!
# One binary payoff table across several contexts

The proposition SharedDecision.conjecture below is a specification, not a
proof. The two checked bounds here apply before any balance or rank hypothesis.
-/

noncomputable section
namespace STE.Operational.SharedDecision
open Finset Incidence Shannon
open scoped Classical

/-- The outcome b has a common name across contexts. Each context has one
copy of every name. The signal and outcome quotients still remember context. -/
structure Model where
  Ω : Type
  B : Type
  [worlds : Fintype Ω]
  [labels : Fintype B]
  [hasLabel : Nonempty B]
  law : Law Ω
  P : Setoid Ω
  Q : Setoid Ω
  label : Quotient Q → B
  copies : Function.Bijective (fun y => (commonLabel P Q (.inr y), label y))

attribute [instance] Model.worlds Model.labels Model.hasLabel

namespace Model
variable (M : Model)

def defect : ℝ := M.law.conditionalInfo M.P M.Q

def prior (a : Quotient M.P) (b : M.B) : ℝ :=
  M.law.predictCommon M.P M.Q (fun y => if M.label y = b then 1 else 0) a

def shift (a : Quotient M.P) (b : M.B) : ℝ :=
  M.law.predict M.P M.Q (fun y => if M.label y = b then 1 else 0) a - M.prior a b

def directions : Submodule ℝ (M.B → ℝ) := Submodule.span ℝ (Set.range M.shift)
def rank : ℕ := Module.finrank ℝ M.directions

/-- Bounds on the common prediction and on concentration of the row space. -/
def balanced : Prop :=
  (∀ a b, 1 ≤ 2 * (Fintype.card M.B : ℝ) * M.prior a b ∧
    (Fintype.card M.B : ℝ) * M.prior a b ≤ 2) ∧
  ∀ v ∈ M.directions, ∀ b, (Fintype.card M.B : ℝ) * (v b)^2 ≤
    2 * (M.rank : ℝ) * ∑ j, (v j)^2

def payoff (f : Bool → M.B → ℝ) (i : Bool) (y : Quotient M.Q) : ℝ := f i (M.label y)

def gain (f : Bool → M.B → ℝ) (π : Quotient M.P → Bool) : ℝ :=
  M.law.policyValue M.P M.Q (M.payoff f) π -
    M.law.policyValue M.P M.Q (M.payoff f) (fun a =>
      M.law.binaryCommon M.P M.Q (M.payoff f) (commonLabel M.P M.Q (.inl a)))

theorem gain_upper (f : Bool → M.B → ℝ) (hf : ∀ i b, f i b ∈ Set.Icc (0 : ℝ) 1)
    (π : Quotient M.P → Bool) : M.gain f π ≤ Real.sqrt (M.defect / 2) :=
  M.law.policy_gain_le_info M.P M.Q (M.payoff f) (fun i y => hf i (M.label y)) π _
    (M.law.binaryCommon_best M.P M.Q (M.payoff f))

theorem gain_zero_attainable (f : Bool → M.B → ℝ) :
    ∃ π, M.gain f π = 0 :=
  ⟨fun a => M.law.binaryCommon M.P M.Q (M.payoff f) (commonLabel M.P M.Q (.inl a)),
    sub_self _⟩

end Model

/-- Proposed universal lower bound. The payoff table sees the label only. -/
def detection : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ M : Model, M.balanced → 0 < M.rank → 0 < M.defect →
    ∃ (f : Bool → M.B → ℝ) (π : Quotient M.P → Bool),
      (∀ i b, f i b ∈ Set.Icc (0 : ℝ) 1) ∧
        c * M.defect ≤ Real.sqrt M.rank * M.gain f π

/-- Proposed matching families at arbitrarily small positive defect. -/
def sharpness : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ r : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε →
    ∃ M : Model, M.balanced ∧ M.rank = r ∧ 0 < M.defect ∧ M.defect < ε ∧
      ∀ f : Bool → M.B → ℝ, (∀ i b, f i b ∈ Set.Icc (0 : ℝ) 1) →
        ∀ π, Real.sqrt M.rank * M.gain f π ≤ K * M.defect

/-- Open. The kernel checks that this is a proposition. -/
def conjecture : Prop := detection ∧ sharpness

end STE.Operational.SharedDecision
