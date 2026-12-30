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
  map_add' f g := by funext e; exact map_add _ _ _
  map_smul' c f := by funext e; exact map_smul _ _ _

theorem mass_diff (G : graph_data I E) (f : I → A → ℚ) :
    mass_cochains (G.diff f) = G.diff (fun i => mass (f i)) := by
  funext e
  simp [mass_cochains, graph_data.diff, map_sub]

/-- Restrict the incidence differential to supported zero-mass cochains. -/
def dK (G : graph_data I E) (S : I → Set A) :
    kernel_zero S →ₗ[ℚ] kernel_one (E := E) (A := A) where
  toFun f := ⟨G.diff f.1.1, by
    intro e
    rw [mass_diff]
    simp [f.2 (G.dst e), f.2 (G.src e)]⟩
  map_add' f g := by ext e a <;> rfl
  map_smul' c f := by ext e a <;> rfl

end STE.Operational
