import Ste.Operational.Literature.R21.Action

/-!
# Northeast paths and interior lifting

Vigneaux v4, Definition 4.5.6, pp. 39–40. We use zero-based indices for
the enumerated outcomes. On the final edge of any complete path one of the
transverse successor indices in clause (1) lies outside its enumeration.
The first vertical support pattern uses the Y bound in the source. We also
use the Y bound in the second pattern, where the source prints the X bound.
The support conditions below are stated only for interior squares. They do
not supply a boundary convention or a global nondegeneracy hypothesis.

The face clause separates its three witnesses from a distinctness condition.
Distinctness gives the full three-outcome simplex used in Proposition 4.5.7.
-/

noncomputable section

namespace STE.Operational.R21

/-- An east edge advances the X coordinate and fixes the Y coordinate. -/
def EastStep {k l : ℕ} (s t : Fin k × Fin l) : Prop :=
  t.1.val = s.1.val + 1 ∧ t.2 = s.2

/-- A north edge fixes the X coordinate and advances the Y coordinate. -/
def NorthStep {k l : ℕ} (s t : Fin k × Fin l) : Prop :=
  t.1 = s.1 ∧ t.2.val = s.2.val + 1

/-- Both successor coordinates of this grid point are available. -/
def InteriorSquare {k l : ℕ} (s : Fin k × Fin l) : Prop :=
  s.1.val + 1 < k ∧ s.2.val + 1 < l

/-- A complete northeast path in the ordered rectangle. -/
structure NEPath (k l : ℕ) where
  steps : ℕ
  vertex : Fin (steps + 1) → Fin k × Fin l
  first : (vertex 0).1.val = 0 ∧ (vertex 0).2.val = 0
  last : (vertex (Fin.last steps)).1.val + 1 = k ∧
    (vertex (Fin.last steps)).2.val + 1 = l
  step : ∀ i : Fin steps,
    EastStep (vertex i.castSucc) (vertex i.succ) ∨
      NorthStep (vertex i.castSucc) (vertex i.succ)

namespace NEPath

variable {k l : ℕ} (p : NEPath k l)

theorem coordinate_sum (i : Fin (p.steps + 1)) :
    (p.vertex i).1.val + (p.vertex i).2.val = i.val := by
  induction i using Fin.induction with
  | zero => simp [p.first.1, p.first.2]
  | succ i ih =>
    simp only [Fin.val_castSucc] at ih
    rcases p.step i with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy]
      simp only [Fin.val_succ]
      omega
    · rw [hx, hy]
      simp only [Fin.val_succ]
      omega

theorem step_count : p.steps + 2 = k + l := by
  have h := p.coordinate_sum (Fin.last p.steps)
  have hx := p.last.1
  have hy := p.last.2
  simp only [Fin.val_last] at h
  omega

/-- The final edge always lacks the transverse successor index required
by its printed support pattern. -/
theorem final_edge_boundary (h : 0 < p.steps) :
    ∃ i : Fin p.steps, i.succ = Fin.last p.steps ∧
      ((EastStep (p.vertex i.castSucc) (p.vertex i.succ) ∧
          (p.vertex i.castSucc).2.val + 1 = l) ∨
       (NorthStep (p.vertex i.castSucc) (p.vertex i.succ) ∧
          (p.vertex i.castSucc).1.val + 1 = k)) := by
  let i : Fin p.steps := ⟨p.steps - 1, by omega⟩
  have hi : i.succ = Fin.last p.steps := Fin.ext (by simp [i]; omega)
  refine ⟨i, hi, ?_⟩
  rcases p.step i with he | hn
  · exact Or.inl ⟨he, by rw [← he.2, hi]; exact p.last.2⟩
  · exact Or.inr ⟨hn, by rw [← hn.1, hi]; exact p.last.1⟩

/-- For the nondegenerate sizes in the source, the literal successor
requirements on every edge cannot hold. -/
theorem not_all_transverse_successors (hk : 2 ≤ k) (hl : 2 ≤ l) :
    ¬ ∀ i : Fin p.steps,
      (EastStep (p.vertex i.castSucc) (p.vertex i.succ) → (p.vertex i.castSucc).2.val + 1 < l) ∧
      (NorthStep (p.vertex i.castSucc) (p.vertex i.succ) → (p.vertex i.castSucc).1.val + 1 < k) := by
  intro h
  have hc := p.step_count
  obtain ⟨i, _, ⟨he, hb⟩ | ⟨hn, hb⟩⟩ := p.final_edge_boundary (by omega)
  · exact (Nat.ne_of_lt ((h i).1 he)) hb
  · exact (Nat.ne_of_lt ((h i).2 hn)) hb

end NEPath

/-- The east lift sends the boundary X outcome to one Y label and every
remaining X outcome to the other. Interchange the last two arguments for
the second source pattern. -/
def eastPattern {k l : ℕ} (a : Fin k) (b b' : Fin l) : Set (Fin k × Fin l) :=
  {z | (z.1 = a ∧ z.2 = b') ∨ (a < z.1 ∧ z.2 = b)}

/-- The north lift sends the boundary Y outcome to one X label and every
remaining Y outcome to the other. Interchange the first two arguments for
the second source pattern. -/
def northPattern {k l : ℕ} (a a' : Fin k) (b : Fin l) : Set (Fin k × Fin l) :=
  {z | (z.1 = a' ∧ z.2 = b) ∨ (z.1 = a ∧ b < z.2)}

theorem eastPattern_column_unique {k l : ℕ} {a : Fin k} {b b' : Fin l}
    {s t : Fin k × Fin l} (hs : s ∈ eastPattern a b b') (ht : t ∈ eastPattern a b b')
    (h : s.1 = t.1) : s.2 = t.2 := by
  rcases hs with ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂⟩ <;>
    rcases ht with ⟨ht₁, ht₂⟩ | ⟨ht₁, ht₂⟩
  · exact hs₂.trans ht₂.symm
  · exact (lt_irrefl a (by simpa only [← h, hs₁] using ht₁)).elim
  · exact (lt_irrefl a (by simpa only [h, ht₁] using hs₁)).elim
  · exact hs₂.trans ht₂.symm

theorem northPattern_row_unique {k l : ℕ} {a a' : Fin k} {b : Fin l}
    {s t : Fin k × Fin l} (hs : s ∈ northPattern a a' b) (ht : t ∈ northPattern a a' b)
    (h : s.2 = t.2) : s.1 = t.1 := by
  rcases hs with ⟨hs₁, hs₂⟩ | ⟨hs₁, hs₂⟩ <;>
    rcases ht with ⟨ht₁, ht₂⟩ | ⟨ht₁, ht₂⟩
  · exact hs₁.trans ht₁.symm
  · exact (lt_irrefl b (by simpa only [← h, hs₂] using ht₂)).elim
  · exact (lt_irrefl b (by simpa only [h, ht₂] using hs₂)).elim
  · exact hs₁.trans ht₁.symm

namespace Law

/-- A finite law is supported on a set when every positive-mass outcome belongs to it. -/
def SupportedOn {A : Type*} [Fintype A] (p : Law A) (S : Set A) : Prop :=
  ∀ x, 0 < p.w x → x ∈ S

end Law

universe u v
variable {O : Type u} [PartialOrder O] {I : FiniteStructure.{u,v} O}

/-- A product with enumerations of its two outcome sets. -/
structure OrderedProduct (I : FiniteStructure.{u,v} O) (m x y : O) (k l : ℕ) where
  isProduct : IsProduct m x y
  rows : Fin k ≃ I.Outcome x
  columns : Fin l ≃ I.Outcome y

namespace OrderedProduct

variable {m x y : O} {k l : ℕ} (D : OrderedProduct I m x y k l)

def grid (z : I.Outcome m) : Fin k × Fin l :=
  (D.rows.symm (I.project D.isProduct.1 z), D.columns.symm (I.project D.isProduct.2.1 z))

theorem grid_injective : Function.Injective D.grid := by
  intro s t h
  apply I.product_injective D.isProduct
  exact Prod.ext (D.rows.symm.injective (congrArg Prod.fst h))
    (D.columns.symm.injective (congrArg Prod.snd h))

local instance pathOutcomeFintype (o : O) : Fintype (I.Outcome o) := by
  letI : Finite (I.Outcome o) := I.outcome_finite o
  exact Fintype.ofFinite _

variable (Q : Adapted I)

/-- The east lift, with the choice of support pattern allowed to depend on the input law. -/
def EastLift (s : Fin k × Fin l) (h : InteriorSquare s) : Prop :=
  let nextColumn : Fin l := ⟨s.2.val + 1, h.2⟩
  ∀ p : ↥(Q.laws x), p.val.SupportedOn {z | s.1 ≤ D.rows.symm z} →
    ∃ q : ↥(Q.laws m), Q.marginal D.isProduct.1 q = p ∧
      (q.val.SupportedOn (D.grid ⁻¹' eastPattern s.1 s.2 nextColumn) ∨
        q.val.SupportedOn (D.grid ⁻¹' eastPattern s.1 nextColumn s.2))

/-- The north lift, with Y's own endpoint used for the tail of either support pattern. -/
def NorthLift (s : Fin k × Fin l) (h : InteriorSquare s) : Prop :=
  let nextRow : Fin k := ⟨s.1.val + 1, h.1⟩
  ∀ p : ↥(Q.laws y), p.val.SupportedOn {z | s.2 ≤ D.columns.symm z} →
    ∃ q : ↥(Q.laws m), Q.marginal D.isProduct.2.1 q = p ∧
      (q.val.SupportedOn (D.grid ⁻¹' northPattern s.1 nextRow s.2) ∨
        q.val.SupportedOn (D.grid ⁻¹' northPattern nextRow s.1 s.2))

def square (s : Fin k × Fin l) : Set (Fin k × Fin l) :=
  {z | s.1.val ≤ z.1.val ∧ z.1.val ≤ s.1.val + 1 ∧
       s.2.val ≤ z.2.val ∧ z.2.val ≤ s.2.val + 1}

/-- All laws supported on the three listed outcomes belong to the family.
The condition allows repeats, which then give a smaller face. -/
def simplexOn (z₀ z₁ z₂ : I.Outcome m) : Prop :=
  ∀ q : Law (I.Outcome m), q.SupportedOn {z₀, z₁, z₂} → q ∈ Q.laws m

/-- The three listed witnesses in the printed face clause, which does not
explicitly require them to be distinct. -/
def CornerFace (s : Fin k × Fin l) : Prop :=
  ∃ z₀ z₁ z₂ : I.Outcome m,
    D.grid z₀ ∈ square s ∧ D.grid z₁ ∈ square s ∧ D.grid z₂ ∈ square s ∧
      simplexOn Q z₀ z₁ z₂

/-- The full three-point face of an interior square, with distinct vertices. -/
def CornerSimplex (s : Fin k × Fin l) : Prop :=
  ∃ z₀ z₁ z₂ : I.Outcome m,
    z₀ ≠ z₁ ∧ z₀ ≠ z₂ ∧ z₁ ≠ z₂ ∧
      D.grid z₀ ∈ square s ∧ D.grid z₁ ∈ square s ∧ D.grid z₂ ∈ square s ∧
      simplexOn Q z₀ z₁ z₂

theorem cornerSimplex_implies_cornerFace {s : Fin k × Fin l} :
    D.CornerSimplex Q s → D.CornerFace Q s := by
  rintro ⟨z₀, z₁, z₂, _, _, _, h⟩
  exact ⟨z₀, z₁, z₂, h⟩

/-- The unambiguous interior hypotheses from the source, with the three local
outcomes required to be distinct. -/
structure InteriorPathLifting (p : NEPath k l) : Prop where
  east : ∀ i : Fin p.steps, EastStep (p.vertex i.castSucc) (p.vertex i.succ) →
    ∀ h : InteriorSquare (p.vertex i.castSucc), D.EastLift Q (p.vertex i.castSucc) h
  north : ∀ i : Fin p.steps, NorthStep (p.vertex i.castSucc) (p.vertex i.succ) →
    ∀ h : InteriorSquare (p.vertex i.castSucc), D.NorthLift Q (p.vertex i.castSucc) h
  corner : ∀ i : Fin (p.steps + 1), InteriorSquare (p.vertex i) → D.CornerSimplex Q (p.vertex i)

end OrderedProduct
end STE.Operational.R21
