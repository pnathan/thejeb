import Ste.Operational.InformationCohomology
import Ste.Operational.ObservationMaps
import Ste.Operational.Noise
import Mathlib.LinearAlgebra.Quotient.Basic

noncomputable section

namespace STE.Operational.InformationPullback

open STE.Operational.Incidence STE.Operational.ObservationMaps

variable {X Y Z : Type*} {P Q : Setoid X} {P' Q' : Setoid Y} {P'' Q'' : Setoid Z}

/-- Pull vertex cochains back along an observation preserving world map. -/
def pull_vertices (f : ObserverMap P Q P' Q') :
    (Vertex P' Q' → ℚ) →ₗ[ℚ] (Vertex P Q → ℚ) where
  toFun g := g ∘ ObserverMap.mapVertices f
  map_add' g h := by funext v; rfl
  map_smul' c g := by funext v; rfl

/-- Pull edge cochains back along an observation preserving world map. -/
def pull_edges (f : ObserverMap P Q P' Q') :
    (Edge P' Q' → ℚ) →ₗ[ℚ] (Edge P Q → ℚ) where
  toFun g := g ∘ ObserverMap.mapEdges f
  map_add' g h := by funext e; rfl
  map_smul' c g := by funext e; rfl

theorem pull_d (f : ObserverMap P Q P' Q') (g : Vertex P' Q' → ℚ) :
    incidence_d P Q (pull_vertices f g) = pull_edges f (incidence_d P' Q' g) := by
  funext e
  change g (ObserverMap.mapVertices f (dst P Q e)) -
      g (ObserverMap.mapVertices f (src P Q e)) =
    g (dst P' Q' (ObserverMap.mapEdges f e)) -
      g (src P' Q' (ObserverMap.mapEdges f e))
  rw [ObserverMap.map_dst, ObserverMap.map_src]

/-- The induced map on degree zero cohomology. -/
def pull_H0 (f : ObserverMap P Q P' Q') : H0 P' Q' →ₗ[ℚ] H0 P Q where
  toFun z := ⟨pull_vertices f z.1, by
    change incidence_d P Q (pull_vertices f z.1) = 0
    rw [pull_d]
    exact congrArg (pull_edges f) z.2⟩
  map_add' z w := by apply Subtype.ext; rfl
  map_smul' c z := by apply Subtype.ext; rfl

theorem pull_H0_common (f : ObserverMap P Q P' Q') (g : Common P' Q' → ℚ) :
    pull_H0 f (common_H0 P' Q' g) = common_H0 P Q (g ∘ ObserverMap.mapLabels f) := by
  apply Subtype.ext
  funext v
  change g (commonLabel P' Q' (ObserverMap.mapVertices f v)) =
    g (ObserverMap.mapLabels f (commonLabel P Q v))
  rw [← ObserverMap.map_label]

/-- Pullback sends boundaries to boundaries. -/
theorem pull_range (f : ObserverMap P Q P' Q') (z : Edge P' Q' → ℚ)
    (hz : z ∈ LinearMap.range (incidence_d P' Q')) :
    pull_edges f z ∈ LinearMap.range (incidence_d P Q) := by
  rcases hz with ⟨g, rfl⟩
  exact ⟨pull_vertices f g, pull_d f g⟩

/-- The induced map on degree one cohomology. -/
def pull_H1 (f : ObserverMap P Q P' Q') : H1 P' Q' →ₗ[ℚ] H1 P Q :=
  (LinearMap.range (incidence_d P' Q')).mapQ (LinearMap.range (incidence_d P Q))
    (pull_edges f) (by
      intro z hz
      rcases hz with ⟨g, rfl⟩
      exact ⟨pull_vertices f g, pull_d f g⟩)

theorem pull_H1_apply (f : ObserverMap P Q P' Q') (z : Edge P' Q' → ℚ) :
    pull_H1 f (Submodule.Quotient.mk z) = Submodule.Quotient.mk (pull_edges f z) := by
  simp [pull_H1, Submodule.mapQ_apply]

theorem pull_id (P Q : Setoid X) :
    pull_H0 (ObserverMap.id P Q) = LinearMap.id ∧
    pull_H1 (ObserverMap.id P Q) = LinearMap.id := by
  constructor
  · apply LinearMap.ext
    intro z
    apply Subtype.ext
    funext v
    change z.1 (ObserverMap.mapVertices (ObserverMap.id P Q) v) = z.1 v
    rw [ObserverMap.maps_id_vertices]
  · apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ z =>
      change Submodule.Quotient.mk (pull_edges (ObserverMap.id P Q) z) =
        Submodule.Quotient.mk z
      apply congrArg Submodule.Quotient.mk
      funext e
      change z (ObserverMap.mapEdges (ObserverMap.id P Q) e) = z e
      rw [ObserverMap.maps_id_edges]

theorem pull_comp (g : ObserverMap P' Q' P'' Q'') (f : ObserverMap P Q P' Q') :
    pull_H0 (ObserverMap.comp g f) = (pull_H0 f).comp (pull_H0 g) ∧
    pull_H1 (ObserverMap.comp g f) = (pull_H1 f).comp (pull_H1 g) := by
  constructor
  · apply LinearMap.ext
    intro z
    apply Subtype.ext
    funext v
    change z.1 (ObserverMap.mapVertices (ObserverMap.comp g f) v) =
      z.1 (ObserverMap.mapVertices g (ObserverMap.mapVertices f v))
    rw [ObserverMap.maps_comp_vertices]
  · apply LinearMap.ext
    intro q
    induction q using Submodule.Quotient.induction_on with
    | _ z =>
      change Submodule.Quotient.mk (pull_edges (ObserverMap.comp g f) z) =
        pull_H1 f (Submodule.Quotient.mk (pull_edges g z))
      rw [pull_H1_apply]
      apply congrArg Submodule.Quotient.mk
      funext e
      change z (ObserverMap.mapEdges (ObserverMap.comp g f) e) =
        z (ObserverMap.mapEdges g (ObserverMap.mapEdges f e))
      rw [ObserverMap.maps_comp_edges]

/-- Pullback along an inclusion of scopes, from smaller scope cohomology to larger scopes. -/
def scope_pull_H1 {V : Type*} {A : V → Type*} (T : Set (∀ v, A v))
    {U U' W W' : Set V} (hU : U ⊆ U') (hW : W ⊆ W') :
    H1 (STE.Observation.obs T U) (STE.Observation.obs T W) →ₗ[ℚ] H1 (STE.Observation.obs T U') (STE.Observation.obs T W') :=
  pull_H1 (ObserverMap.restrict_scopes T hU hW)

/-- Pullback along a relaxation of the noise budget. -/
def noise_pull_H1 {I V : Type*} [Fintype I] {A : V → Type*}
    (E : I → (∀ v, A v) → Prop) {r s : ℕ} (hrs : r ≤ s) (U W : Set V) :
    H1 (STE.Observation.obs (STE.Operational.Noise.feasible E s) U)
      (STE.Observation.obs (STE.Operational.Noise.feasible E s) W) →ₗ[ℚ]
    H1 (STE.Observation.obs (STE.Operational.Noise.feasible E r) U)
      (STE.Observation.obs (STE.Operational.Noise.feasible E r) W) :=
  pull_H1 (ObserverMap.include_worlds (STE.Operational.Noise.noise_mono E hrs) U W)

theorem noise_pull_id {I V : Type*} [Fintype I] {A : V → Type*}
    (E : I → (∀ v, A v) → Prop) (r : ℕ) (U W : Set V) :
    noise_pull_H1 E (le_rfl : r ≤ r) U W = LinearMap.id := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    change Submodule.Quotient.mk
      (pull_edges (ObserverMap.include_worlds
        (STE.Operational.Noise.noise_mono E (le_rfl : r ≤ r)) U W) z) =
        Submodule.Quotient.mk z
    apply congrArg Submodule.Quotient.mk
    funext e
    induction e using Quotient.ind with | _ x => rfl

theorem noise_pull_comp {I V : Type*} [Fintype I] {A : V → Type*}
    (E : I → (∀ v, A v) → Prop) {r s t : ℕ} (hrs : r ≤ s) (hst : s ≤ t) (U W : Set V) :
    noise_pull_H1 E (hrs.trans hst) U W =
      (noise_pull_H1 E hrs U W).comp (noise_pull_H1 E hst U W) := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    change Submodule.Quotient.mk
      (pull_edges (ObserverMap.include_worlds
        (STE.Operational.Noise.noise_mono E (hrs.trans hst)) U W) z) =
      Submodule.Quotient.mk (pull_edges (ObserverMap.include_worlds
        (STE.Operational.Noise.noise_mono E hrs) U W)
        (pull_edges (ObserverMap.include_worlds
          (STE.Operational.Noise.noise_mono E hst) U W) z))
    apply congrArg Submodule.Quotient.mk
    funext e
    induction e using Quotient.ind with | _ x => rfl

theorem scope_pull_id {V : Type*} {A : V → Type*} (T : Set (∀ v, A v))
    (U W : Set V) : scope_pull_H1 T (Set.Subset.refl U) (Set.Subset.refl W) = LinearMap.id := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    change Submodule.Quotient.mk
      (pull_edges (ObserverMap.restrict_scopes T (Set.Subset.refl U) (Set.Subset.refl W)) z) =
        Submodule.Quotient.mk z
    apply congrArg Submodule.Quotient.mk
    funext e
    induction e using Quotient.ind with | _ x => rfl

theorem scope_pull_comp {V : Type*} {A : V → Type*} (T : Set (∀ v, A v))
    {U U' U'' W W' W'' : Set V} (h₁ : U ⊆ U') (h₂ : U' ⊆ U'')
    (k₁ : W ⊆ W') (k₂ : W' ⊆ W'') :
    scope_pull_H1 T (h₁.trans h₂) (k₁.trans k₂) =
      (scope_pull_H1 T h₂ k₂).comp (scope_pull_H1 T h₁ k₁) := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    change Submodule.Quotient.mk
      (pull_edges (ObserverMap.restrict_scopes T (h₁.trans h₂) (k₁.trans k₂)) z) =
      Submodule.Quotient.mk (pull_edges (ObserverMap.restrict_scopes T h₂ k₂)
        (pull_edges (ObserverMap.restrict_scopes T h₁ k₁) z))
    apply congrArg Submodule.Quotient.mk
    funext e
    induction e using Quotient.ind with | _ x => rfl

theorem noise_scope_square {I V : Type*} [Fintype I] {A : V → Type*}
    (E : I → (∀ v, A v) → Prop) {r s : ℕ} (hrs : r ≤ s)
    {U U' W W' : Set V} (hU : U ⊆ U') (hW : W ⊆ W') :
    (noise_pull_H1 E hrs U' W').comp
      (scope_pull_H1 (STE.Operational.Noise.feasible E s) hU hW) =
    (scope_pull_H1 (STE.Operational.Noise.feasible E r) hU hW).comp
      (noise_pull_H1 E hrs U W) := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ z =>
    change Submodule.Quotient.mk
      (pull_edges (ObserverMap.include_worlds
        (STE.Operational.Noise.noise_mono E hrs) U' W')
        (pull_edges (ObserverMap.restrict_scopes (STE.Operational.Noise.feasible E s) hU hW) z)) =
      Submodule.Quotient.mk
        (pull_edges (ObserverMap.restrict_scopes (STE.Operational.Noise.feasible E r) hU hW)
          (pull_edges (ObserverMap.include_worlds
            (STE.Operational.Noise.noise_mono E hrs) U W) z))
    apply congrArg Submodule.Quotient.mk
    funext e
    exact congrArg z (ObserverMap.observation_square_edges
      (STE.Operational.Noise.noise_mono E hrs) hU hW e)

end STE.Operational.InformationPullback
