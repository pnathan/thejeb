import Ste.Operational.Incidence
import Ste.Operational.ObservationSections

namespace STE.Operational.ObservationMaps
open STE.Operational.Incidence STE.Observation

variable {X Y Z : Type*} {P Q : Setoid X} {P' Q' : Setoid Y} {P'' Q'' : Setoid Z}

/-- A map of worlds preserving each observation relation. -/
structure ObserverMap (P Q : Setoid X) (P' Q' : Setoid Y) where
  toFun : X → Y
  respectsP : ∀ ⦃x y⦄, P x y → P' (toFun x) (toFun y)
  respectsQ : ∀ ⦃x y⦄, Q x y → Q' (toFun x) (toFun y)

namespace ObserverMap

def id (P Q : Setoid X) : ObserverMap P Q P Q := ⟨_root_.id, fun _ _ h => h, fun _ _ h => h⟩
def comp (g : ObserverMap P' Q' P'' Q'') (f : ObserverMap P Q P' Q') : ObserverMap P Q P'' Q'' :=
  ⟨g.toFun ∘ f.toFun, fun _ _ h => g.respectsP (f.respectsP h), fun _ _ h => g.respectsQ (f.respectsQ h)⟩

def mapVertices (f : ObserverMap P Q P' Q') : Vertex P Q → Vertex P' Q' :=
  Sum.map (Quotient.map f.toFun (fun _ _ h => f.respectsP h))
    (Quotient.map f.toFun (fun _ _ h => f.respectsQ h))

def mapEdges (f : ObserverMap P Q P' Q') : Edge P Q → Edge P' Q' :=
  Quotient.map f.toFun (fun _ _ h => Setoid.inf_iff_and.mpr
    ⟨f.respectsP (Setoid.inf_iff_and.mp h).1, f.respectsQ (Setoid.inf_iff_and.mp h).2⟩)

theorem map_src (f : ObserverMap P Q P' Q') (e : Edge P Q) :
    mapVertices f (src P Q e) = src P' Q' (mapEdges f e) := by
  induction e using Quotient.ind with | _ x => rfl

theorem map_dst (f : ObserverMap P Q P' Q') (e : Edge P Q) :
    mapVertices f (dst P Q e) = dst P' Q' (mapEdges f e) := by
  induction e using Quotient.ind with | _ x => rfl

def mapLabels (f : ObserverMap P Q P' Q') : Common P Q → Common P' Q' :=
  Quotient.map f.toFun (fun _ _ h =>
    (show P ⊔ Q ≤ Setoid.comap f.toFun (P' ⊔ Q') from
      sup_le (fun _ _ h => (show P' ≤ P' ⊔ Q' from le_sup_left) (f.respectsP h))
        (fun _ _ h => (show Q' ≤ P' ⊔ Q' from le_sup_right) (f.respectsQ h))) h)

theorem map_label (f : ObserverMap P Q P' Q') (v : Vertex P Q) :
    mapLabels f (commonLabel P Q v) = commonLabel P' Q' (mapVertices f v) := by
  cases v with
  | inl a => induction a using Quotient.ind with | _ x => rfl
  | inr b => induction b using Quotient.ind with | _ x => rfl

theorem maps_id_vertices (v : Vertex P Q) : mapVertices (id P Q) v = v := by
  cases v with
  | inl a => induction a using Quotient.ind with | _ x => rfl
  | inr b => induction b using Quotient.ind with | _ x => rfl

theorem maps_id_edges (e : Edge P Q) : mapEdges (id P Q) e = e := by
  induction e using Quotient.ind with | _ x => rfl

theorem maps_id_labels (c : Common P Q) : mapLabels (id P Q) c = c := by
  induction c using Quotient.ind with | _ x => rfl

theorem maps_comp_vertices (g : ObserverMap P' Q' P'' Q'') (f : ObserverMap P Q P' Q')
    (v : Vertex P Q) : mapVertices (comp g f) v = mapVertices g (mapVertices f v) := by
  cases v with
  | inl a => induction a using Quotient.ind with | _ x => rfl
  | inr b => induction b using Quotient.ind with | _ x => rfl

theorem maps_comp_edges (g : ObserverMap P' Q' P'' Q'') (f : ObserverMap P Q P' Q')
    (e : Edge P Q) : mapEdges (comp g f) e = mapEdges g (mapEdges f e) := by
  induction e using Quotient.ind with | _ x => rfl

theorem maps_comp_labels (g : ObserverMap P' Q' P'' Q'') (f : ObserverMap P Q P' Q')
    (c : Common P Q) : mapLabels (comp g f) c = mapLabels g (mapLabels f c) := by
  induction c using Quotient.ind with | _ x => rfl

variable {V : Type*} {A : V → Type*} {T T' : Set (∀ v, A v)} {U U' W W' : Set V}

def restrict_scopes (T : Set (∀ v, A v)) (hU : U ⊆ U') (hW : W ⊆ W') :
    ObserverMap (obs T U') (obs T W') (obs T U) (obs T W) :=
  ⟨_root_.id, obs_refines T hU, obs_refines T hW⟩

def include_worlds (h : T' ⊆ T) (U W : Set V) :
    ObserverMap (obs T' U) (obs T' W) (obs T U) (obs T W) :=
  ⟨Set.inclusion h, fun _ _ hxy => hxy, fun _ _ hxy => hxy⟩

theorem restrict_left (hU : U ⊆ U') (hW : W ⊆ W') (a : Quotient (obs T U')) :
    mapVertices (restrict_scopes T hU hW) (Sum.inl a) =
      Sum.inl (Setoid.map_of_le (obs_refines T hU) a) := by
  induction a using Quotient.ind with | _ x => rfl

theorem restrict_right (hU : U ⊆ U') (hW : W ⊆ W') (b : Quotient (obs T W')) :
    mapVertices (restrict_scopes T hU hW) (Sum.inr b) =
      Sum.inr (Setoid.map_of_le (obs_refines T hW) b) := by
  induction b using Quotient.ind with | _ x => rfl

theorem observation_square_vertices (h : T' ⊆ T) (hU : U ⊆ U') (hW : W ⊆ W')
    (v : Vertex (obs T' U') (obs T' W')) :
    mapVertices (restrict_scopes T hU hW) (mapVertices (include_worlds h U' W') v) =
    mapVertices (include_worlds h U W) (mapVertices (restrict_scopes T' hU hW) v) := by
  cases v with
  | inl a => induction a using Quotient.ind with | _ x => rfl
  | inr b => induction b using Quotient.ind with | _ x => rfl

theorem observation_square_edges (h : T' ⊆ T) (hU : U ⊆ U') (hW : W ⊆ W')
    (e : Edge (obs T' U') (obs T' W')) :
    mapEdges (restrict_scopes T hU hW) (mapEdges (include_worlds h U' W') e) =
    mapEdges (include_worlds h U W) (mapEdges (restrict_scopes T' hU hW) e) := by
  induction e using Quotient.ind with | _ x => rfl

end ObserverMap
end STE.Operational.ObservationMaps
