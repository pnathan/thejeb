import Ste.Operational.ObservationLattice

/-! Incidence data for two observations and the universal common label. -/
namespace STE.Operational.Incidence

variable {X : Type*} (P Q : Setoid X)

abbrev Vertex := Quotient P ⊕ Quotient Q
abbrev Edge := Quotient (P ⊓ Q)
abbrev Common := Quotient (P ⊔ Q)

def src : Edge P Q → Vertex P Q :=
  Quotient.lift (fun x => Sum.inl (Quotient.mk P x))
    (fun _ _ h => congrArg Sum.inl (Quotient.sound (Setoid.inf_iff_and.mp h).1))

def dst : Edge P Q → Vertex P Q :=
  Quotient.lift (fun x => Sum.inr (Quotient.mk Q x))
    (fun _ _ h => congrArg Sum.inr (Quotient.sound (Setoid.inf_iff_and.mp h).2))

@[simp] theorem src_mk (x : X) : src P Q (Quotient.mk (P ⊓ Q) x) = Sum.inl (Quotient.mk P x) := rfl
@[simp] theorem dst_mk (x : X) : dst P Q (Quotient.mk (P ⊓ Q) x) = Sum.inr (Quotient.mk Q x) := rfl

theorem edge_injective {e e' : Edge P Q} (hs : src P Q e = src P Q e')
    (hd : dst P Q e = dst P Q e') : e = e' := by
  induction e using Quotient.ind with | _ x =>
  induction e' using Quotient.ind with | _ y =>
  apply Quotient.sound
  apply Setoid.inf_iff_and.mpr
  exact ⟨Quotient.exact (Sum.inl.inj hs), Quotient.exact (Sum.inr.inj hd)⟩

def commonLabel : Vertex P Q → Common P Q :=
  Sum.elim (Quotient.map id (fun _ _ h => Setoid.le_def.mp le_sup_left h))
    (Quotient.map id (fun _ _ h => Setoid.le_def.mp le_sup_right h))

@[simp] theorem commonLabel_left (x : X) :
    commonLabel P Q (Sum.inl (Quotient.mk P x)) = Quotient.mk (P ⊔ Q) x := rfl
@[simp] theorem commonLabel_right (x : X) :
    commonLabel P Q (Sum.inr (Quotient.mk Q x)) = Quotient.mk (P ⊔ Q) x := rfl

theorem label_agrees (e : Edge P Q) : commonLabel P Q (src P Q e) = commonLabel P Q (dst P Q e) := by
  induction e using Quotient.ind with | _ x => rfl

theorem label_onto (c : Common P Q) :
    (∃ a : Quotient P, commonLabel P Q (Sum.inl a) = c) ∧
    (∃ b : Quotient Q, commonLabel P Q (Sum.inr b) = c) := by
  induction c using Quotient.ind with | _ x => exact ⟨⟨Quotient.mk P x, rfl⟩, ⟨Quotient.mk Q x, rfl⟩⟩

def Agrees {Y : Type*} (f : Vertex P Q → Y) : Prop :=
  ∀ e, f (src P Q e) = f (dst P Q e)

theorem agree_respects_P {Y : Type*} (f : Vertex P Q → Y) {x y : X} (h : P x y) :
    f (Sum.inl (Quotient.mk P x)) = f (Sum.inl (Quotient.mk P y)) := by
  rw [Quotient.sound h]

theorem agree_respects_Q {Y : Type*} (f : Vertex P Q → Y) (hf : Agrees P Q f)
    {x y : X} (h : Q x y) :
    f (Sum.inl (Quotient.mk P x)) = f (Sum.inl (Quotient.mk P y)) := by
  calc
    _ = f (Sum.inr (Quotient.mk Q x)) := hf (Quotient.mk (P ⊓ Q) x)
    _ = f (Sum.inr (Quotient.mk Q y)) := congrArg (fun z => f (Sum.inr z)) (Quotient.sound h)
    _ = f (Sum.inl (Quotient.mk P y)) := (hf (Quotient.mk (P ⊓ Q) y)).symm

theorem agree_respects_K {Y : Type*} (f : Vertex P Q → Y) (hf : Agrees P Q f)
    {x y : X} (h : (P ⊔ Q) x y) :
    f (Sum.inl (Quotient.mk P x)) = f (Sum.inl (Quotient.mk P y)) := by
  let R : Setoid X := Setoid.ker (fun x => f (Sum.inl (Quotient.mk P x)))
  have hle : P ⊔ Q ≤ R := sup_le (fun _ _ h => agree_respects_P P Q f h)
    (fun _ _ h => agree_respects_Q P Q f hf h)
  exact hle h

def common_descend {Y : Type*} (f : Vertex P Q → Y) (hf : Agrees P Q f) : Common P Q → Y :=
  Quotient.lift (fun x => f (Sum.inl (Quotient.mk P x)))
    (fun _ _ h => agree_respects_K P Q f hf h)

@[simp] theorem common_descend_left {Y : Type*} (f : Vertex P Q → Y) (hf : Agrees P Q f)
    (a : Quotient P) : common_descend P Q f hf (commonLabel P Q (Sum.inl a)) = f (Sum.inl a) := by
  induction a using Quotient.ind with | _ x => rfl

@[simp] theorem common_descend_right {Y : Type*} (f : Vertex P Q → Y) (hf : Agrees P Q f)
    (b : Quotient Q) : common_descend P Q f hf (commonLabel P Q (Sum.inr b)) = f (Sum.inr b) := by
  induction b using Quotient.ind with | _ x => exact hf (Quotient.mk (P ⊓ Q) x)

theorem common_universal {Y : Type*} (f : Vertex P Q → Y) :
    Agrees P Q f ↔ ∃! g : Common P Q → Y, f = g ∘ commonLabel P Q := by
  constructor
  · intro hf
    refine ⟨common_descend P Q f hf, ?_, ?_⟩
    · funext v
      cases v with
      | inl a => exact (common_descend_left P Q f hf a).symm
      | inr b => exact (common_descend_right P Q f hf b).symm
    · intro g hg
      funext c
      obtain ⟨⟨a, ha⟩, _⟩ := label_onto P Q c
      rw [← ha, common_descend_left]
      exact (congrFun hg (Sum.inl a)).symm
  · rintro ⟨g, rfl, _⟩ e
    exact congrArg g (label_agrees P Q e)

/-- A pair of observation classes is hit by a joint class. -/
def Hit (a : Quotient P) (b : Quotient Q) : Prop :=
  ∃ e : Edge P Q, src P Q e = Sum.inl a ∧ dst P Q e = Sum.inr b

theorem cell_inhabited (x y : X) :
    Hit P Q (Quotient.mk P x) (Quotient.mk Q y) ↔ Observation.Step P Q x y := by
  constructor
  · rintro ⟨e, hs, hd⟩
    induction e using Quotient.ind with | _ z =>
    exact ⟨z, P.symm' (Quotient.exact (Sum.inl.inj hs)),
      Quotient.exact (Sum.inr.inj hd)⟩
  · rintro ⟨z, hp, hq⟩
    exact ⟨Quotient.mk (P ⊓ Q) z,
      congrArg Sum.inl (Quotient.sound (P.symm' hp)),
      congrArg Sum.inr (Quotient.sound hq)⟩

/-- Each pair of classes with the same common label is represented by a world. -/
def Full : Prop := ∀ (a : Quotient P) (b : Quotient Q),
  commonLabel P Q (Sum.inl a) = commonLabel P Q (Sum.inr b) → Hit P Q a b

theorem component_rectangle : Full P Q ↔
    ∀ x y : X, (P ⊔ Q).r x y → Observation.Step P Q x y := by
  constructor
  · intro h x y hxy
    apply (cell_inhabited P Q x y).mp
    exact h _ _ (Quotient.sound hxy)
  · intro h a b hab
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    apply (cell_inhabited P Q x y).mpr
    exact h x y (Quotient.exact hab)

theorem full_of_commute (h : Observation.CommuteRel P Q) : Full P Q :=
  (component_rectangle P Q).mpr (fun _ _ hxy => Observation.sup_le_step P Q h hxy)

theorem commute_of_full (h : Full P Q) : Observation.CommuteRel P Q := by
  intro x y
  constructor
  · intro hxy
    have hyx := (component_rectangle P Q).mp h y x
      ((P ⊔ Q).symm' (Observation.step_le_sup P Q hxy))
    obtain ⟨z, hp, hq⟩ := hyx
    exact ⟨z, Q.symm' hq, P.symm' hp⟩
  · rintro ⟨z, hq, hp⟩
    exact (component_rectangle P Q).mp h x y
      ((P ⊔ Q).symm' (Observation.step_le_sup P Q
        ⟨z, P.symm' hp, Q.symm' hq⟩))

theorem glue_support {V : Type*} {A : V → Type*} (T : Set (∀ v, A v)) (U W : Set V) :
    Observation.PairGlues T U W ↔
      Observation.obs T U ⊔ Observation.obs T W = Observation.obs T (U ∩ W) ∧
      Full (Observation.obs T U) (Observation.obs T W) := by
  rw [Observation.pairGlues_iff_common_and_commute]
  exact and_congr_right (fun _ => ⟨full_of_commute _ _, commute_of_full _ _⟩)

end STE.Operational.Incidence
