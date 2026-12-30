import Ste.Operational.Basic
import Ste.Operational.Graph
import Ste.Operational.Mass
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.LinearAlgebra.Quotient.Basic

namespace STE.Operational

variable {I E A : Type*} [Fintype A]

/-- Vertex cochains whose action at each vertex lies in its allowed set. -/
def vertex_space (S : I → Set A) : Submodule ℚ (I → A → ℚ) where
  carrier := {f | ∀ i, f i ∈ supported (S i)}
  zero_mem' := by intro i; exact Submodule.zero_mem _
  add_mem' := by
    intro f g hf hg i
    exact Submodule.add_mem _ (hf i) (hg i)
  smul_mem' := by
    intro c f hf i
    exact Submodule.smul_mem _ c (hf i)

/-- Supported vertex cochains with zero mass at each vertex. -/
def kernel_zero (S : I → Set A) : Submodule ℚ (vertex_space S) where
  carrier := {f | ∀ i, mass (f.1 i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg i
    simp [map_add, hf i, hg i]
  smul_mem' := by
    intro c f hf i
    simp [map_smul, hf i]

/-- Edge cochains with zero mass on every edge. -/
def kernel_one : Submodule ℚ (E → A → ℚ) where
  carrier := {f | ∀ e, mass (f e) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg e
    simp [map_add, hf e, hg e]
  smul_mem' := by
    intro c f hf e
    simp [map_smul, hf e]

def mass_cochains : (E → A → ℚ) →ₗ[ℚ] (E → ℚ) where
  toFun f e := mass (f e)
  map_add' f g := by funext e; exact (mass (A := A)).map_add (f e) (g e)
  map_smul' c f := by funext e; exact (mass (A := A)).map_smul c (f e)

theorem mass_diff (G : graph_data I E) (f : I → A → ℚ) :
    mass_cochains (G.diff f) = G.diff (fun i => mass (f i)) := by
  funext e
  simp [mass_cochains, graph_data.diff, map_sub]

/-- Restrict the incidence differential to supported zero-mass cochains. -/
def dK (G : graph_data I E) (S : I → Set A) :
    kernel_zero S →ₗ[ℚ] kernel_one (E := E) (A := A) where
  toFun f := ⟨G.diff f.1.1, by
    intro e
    change mass_cochains (G.diff f.1.1) e = 0
    have hh := congrFun (mass_diff G f.1.1) e
    rw [hh]
    simp [graph_data.diff, f.2 (G.dst e), f.2 (G.src e)]⟩
  map_add' f g := by
    apply Subtype.ext
    exact (G.diffLinear (B := A → ℚ)).map_add f.1.1 g.1.1
  map_smul' c f := by
    apply Subtype.ext
    exact (G.diffLinear (B := A → ℚ)).map_smul c f.1.1

/-- A supported vertex cochain normalized to mass one at every vertex. -/
def Lift (S : I → Set A) :=
  {f : I → A → ℚ // ∀ i, f i ∈ supported (S i) ∧ mass (f i) = 1}

/-- A point mass at an allowed action supplies a normalized lift. -/
noncomputable def lift_exists (S : I → Set A)
    (hS : ∀ i, (S i).Nonempty) : Lift S := by
  classical
  refine ⟨fun i => delta (Classical.choose (hS i)), ?_⟩
  intro i
  exact ⟨delta_supported (Classical.choose_spec (hS i)), mass_delta _⟩

/-- The gradient of a lift is a zero-mass edge cochain. -/
def representative (G : graph_data I E) (S : I → Set A) (f : Lift S) :
    kernel_one (E := E) (A := A) := by
  refine ⟨G.diff f.1, ?_⟩
  intro e
  change mass_cochains (G.diff f.1) e = 0
  have hh := congrFun (mass_diff G f.1) e
  rw [hh]
  simp [graph_data.diff, f.2 (G.dst e), f.2 (G.src e)]

/-- The difference between two normalized lifts is a supported zero-mass cochain. -/
def lift_difference (S : I → Set A) (f g : Lift S) : kernel_zero S := by
  refine ⟨⟨fun i => f.1 i - g.1 i, ?_⟩, ?_⟩
  · intro i
    exact Submodule.sub_mem _ (f.2 i).1 (g.2 i).1
  · intro i
    simp [map_sub, (f.2 i).2, (g.2 i).2]

/-- The difference between lift gradients is in the image of the restricted differential. -/
theorem independent_mod_range (G : graph_data I E) (S : I → Set A)
    (f g : Lift S) : representative G S f - representative G S g ∈ (dK G S).range := by
  refine ⟨lift_difference S f g, ?_⟩
  apply Subtype.ext
  change G.diff (fun i => f.1 i - g.1 i) = G.diff f.1 - G.diff g.1
  exact (G.diffLinear (B := A → ℚ)).map_sub f.1 g.1

/-- The obstruction quotient is zero-mass edge cochains modulo gradients of supported
zero-mass vertex cochains. -/
abbrev obstruction_group (G : graph_data I E) (S : I → Set A) :=
  (kernel_one (E := E) (A := A)) ⧸ (dK G S).range

def obstruction (G : graph_data I E) (S : I → Set A) (f : Lift S) :
    obstruction_group G S := Submodule.Quotient.mk (representative G S f)

theorem independent (G : graph_data I E) (S : I → Set A) (f g : Lift S) :
    obstruction G S f = obstruction G S g := by
  change Submodule.Quotient.mk (representative G S f) =
    Submodule.Quotient.mk (representative G S g)
  apply (Submodule.Quotient.eq (dK G S).range).2
  exact independent_mod_range G S f g

theorem vanishes_iff_range (G : graph_data I E) (S : I → Set A) (f : Lift S) :
    obstruction G S f = 0 ↔ representative G S f ∈ (dK G S).range := by
  change Submodule.Quotient.mk (representative G S f) = 0 ↔ _
  exact Submodule.Quotient.mk_eq_zero _


/-- Correct a lift by subtracting a supported zero-mass vertex cochain. -/
def correct_lift (S : I → Set A) (f : Lift S) (h : kernel_zero S) : Lift S := by
  refine ⟨fun i => f.1 i - h.1.1 i, ?_⟩
  intro i
  refine ⟨Submodule.sub_mem _ (f.2 i).1 (h.1.2 i), ?_⟩
  simp [map_sub, (f.2 i).2, h.2 i]

theorem correct_agrees (G : graph_data I E) (S : I → Set A) (f : Lift S)
    (h : kernel_zero S) (hh : dK G S h = representative G S f) :
    G.diff (correct_lift S f h).1 = 0 := by
  have hdiff : G.diff h.1.1 = G.diff f.1 := congrArg Subtype.val hh
  have hmap : G.diff (fun i => f.1 i - h.1.1 i) = G.diff f.1 - G.diff h.1.1 :=
    (G.diffLinear (B := A → ℚ)).map_sub f.1 h.1.1
  change G.diff (fun i => f.1 i - h.1.1 i) = 0
  rw [hmap, hdiff]
  simp

/-- A flat normalized lift on a connected nonempty graph yields a common allowed action. -/
theorem flat_to_common (G : graph_data I E) [Nonempty I] (S : I → Set A)
    (hc : G.connected) (f : Lift S) (hflat : G.diff f.1 = 0) : ∃ a, ∀ i, a ∈ S i := by
  classical
  obtain ⟨base⟩ := ‹Nonempty I›
  have hagree : G.edge_agree f.1 := (G.diff_zero_iff f.1).mp hflat
  have hconst := G.agree_constant (B := A → ℚ) hc hagree
  obtain ⟨a, ha⟩ := mass_one_support (f.1 base) (f.2 base).2
  refine ⟨a, ?_⟩
  intro i
  by_contra hnot
  have hzero := (f.2 i).1 a hnot
  have heq := congrFun (hconst base i) a
  exact ha (heq.trans hzero)

/-- A common allowed action gives a constant normalized flat lift. -/
noncomputable def common_lift (S : I → Set A) (a : A) (ha : ∀ i, a ∈ S i) : Lift S := by
  refine ⟨fun _ => delta a, ?_⟩
  intro i
  exact ⟨delta_supported (ha i), mass_delta a⟩

theorem common_to_flat (G : graph_data I E) (S : I → Set A) (a : A)
    (ha : ∀ i, a ∈ S i) : G.diff (common_lift S a ha).1 = 0 := by
  apply G.diff_constant (delta a)
  intro i
  rfl

theorem obstruction_iff (G : graph_data I E) [Nonempty I] (S : I → Set A)
    (hc : G.connected) (f : Lift S) :
    obstruction G S f = 0 ↔ ∃ a, ∀ i, a ∈ S i := by
  constructor
  · intro hzero
    obtain ⟨h, hh⟩ := (vanishes_iff_range G S f).mp hzero
    exact flat_to_common G S hc (correct_lift S f h) (correct_agrees G S f h hh)
  · rintro ⟨a, ha⟩
    let g := common_lift S a ha
    have hg : representative G S g = 0 := by
      apply Subtype.ext
      exact common_to_flat G S a ha
    calc
      obstruction G S f = obstruction G S g := independent G S f g
      _ = 0 := by
        change Submodule.Quotient.mk (representative G S g) = 0
        rw [hg]
        exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.zero_mem _)

theorem graph_independence {E₁ E₂ : Type*} (G₁ : graph_data I E₁) (G₂ : graph_data I E₂)
    [Nonempty I] (S : I → Set A) (hc₁ : G₁.connected) (hc₂ : G₂.connected)
    (f₁ : Lift S) (f₂ : Lift S) :
    (obstruction G₁ S f₁ = 0) ↔ (obstruction G₂ S f₂ = 0) := by
  rw [obstruction_iff G₁ S hc₁ f₁, obstruction_iff G₂ S hc₂ f₂]


end STE.Operational
