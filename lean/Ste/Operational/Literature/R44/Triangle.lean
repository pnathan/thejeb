import Ste.Operational.Literature.R21.Entropy

/-!
# Equal local entropies with different extension behavior

A finite empirical model for the three binary pair contexts AB, BC, AC.
The signs require equality or inequality on an edge. The parity condition
tests existence of a joint probability law, not just a joint assignment.
This is a classical compatibility test for R44 Chapter 2.
-/
noncomputable section
namespace STE.Operational.Triangle
open R21 Finset

def fair : Law Bool where
  w _ := 1 / 2
  nonneg _ := by norm_num
  total := by norm_num

def pair (b : Bool) (x : Bool) := (x, x ^^ b)
def edge (b : Bool) := fair.push (pair b)

theorem flip_fair (a : Bool) : fair.push (fun x => x ^^ a) = fair := by
  apply Law.ext_weights
  intro x
  cases x <;> cases a <;> norm_num [Law.push, fair]

theorem compatible (b : Bool) :
    (edge b).push Prod.fst = fair ∧ (edge b).push Prod.snd = fair := by
  unfold edge
  rw [Law.push_comp, Law.push_comp]
  exact ⟨fair.push_id, flip_fair b⟩

theorem edge_entropy (b : Bool) : (edge b).entropy = fair.entropy := by
  rw [edge, Law.push_entropy_eq, Law.entropy_eq]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  cases b <;> cases x <;> norm_num [Law.push, fair, pair]

abbrev World := Bool × Bool × Bool
def ab (w : World) := (w.1, w.2.1)
def bc (w : World) := (w.2.1, w.2.2)
def ac (w : World) := (w.1, w.2.2)

def Extends (a b c : Bool) : Prop :=
  ∃ p : Law World, p.push ab = edge a ∧ p.push bc = edge b ∧ p.push ac = edge c

theorem supported {p : Law World} {w : World} (hw : 0 < p.w w)
    (f : World → Bool × Bool) {a : Bool} (hf : p.push f = edge a) :
    (f w).2 = ((f w).1 ^^ a) := by
  have hp : 0 < (p.push f).w (f w) := by
    change 0 < ∑ x, if f x = f w then p.w x else 0
    refine sum_pos' (fun x _ => by split <;> simp [p.nonneg]) ⟨w, mem_univ w, ?_⟩
    simp [hw]
  rw [hf] at hp
  by_contra hn
  have ne (x : Bool) : pair a x ≠ f w := by
    intro e
    apply hn
    rw [← e]
    rfl
  simp [edge, Law.push, ne] at hp

theorem parity (a b c : Bool) : Extends a b c ↔ c = (a ^^ b) := by
  constructor
  · rintro ⟨p, ha, hb, hc⟩
    obtain ⟨w, hw⟩ : ∃ w, 0 < p.w w := by
      by_contra! hn
      have h := Finset.sum_nonpos (s := univ) (fun i _ => hn i)
      rw [p.total] at h
      norm_num at h
    have e₁ : w.2.1 = (w.1 ^^ a) := supported hw ab ha
    have e₂ : w.2.2 = (w.2.1 ^^ b) := supported hw bc hb
    have e₃ : w.2.2 = (w.1 ^^ c) := supported hw ac hc
    rw [e₁, Bool.xor_assoc, e₃] at e₂
    exact (show ∀ i j k : Bool, (i ^^ j) = (i ^^ k) → j = k by decide) _ _ _ e₂
  · rintro rfl
    let triple (x : Bool) : World := (x, x ^^ a, (x ^^ a) ^^ b)
    refine ⟨fair.push triple, ?_, ?_, ?_⟩
    · rw [Law.push_comp]; rfl
    · rw [Law.push_comp]
      change fair.push (pair b ∘ (fun x => x ^^ a)) = _
      rw [← Law.push_comp, flip_fair]; rfl
    · rw [Law.push_comp]
      have eq : ac ∘ triple = pair (a ^^ b) := by
        funext x
        simp [triple, ac, pair]
      rw [eq]; rfl

theorem same_entropies :
    (edge false).entropy = (edge true).entropy ∧
      Extends false false false ∧ ¬ Extends true true true := by
  rw [edge_entropy, edge_entropy, parity, parity]
  simp

end STE.Operational.Triangle
