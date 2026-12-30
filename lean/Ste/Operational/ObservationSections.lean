import Ste.Operational.ObservationLattice

/-!
# Observation classes and local sections

Observation classes index the local sections realized by feasible worlds.
The identification respects restriction of scopes and inclusion of feasible sets.
-/

namespace STE.Operational

open STE.Observation

variable {V : Type*} {A : V → Type*}
variable {T T' : Set (∀ v, A v)} {U W : Set V}

/-- Restrict a feasible world to a genuine local section. -/
def sectionMap (T : Set (∀ v, A v)) (U : Set V) (x : T) : ↥(localSections T U) :=
  ⟨U.restrict x.val, restrict_mem_localSections U x.property⟩

theorem section_surjective (T : Set (∀ v, A v)) (U : Set V) :
    Function.Surjective (sectionMap T U) := by
  intro s
  obtain ⟨x, hx, hxs⟩ := mem_localSections.mp s.property
  exact ⟨⟨x, hx⟩, Subtype.ext hxs⟩

theorem section_kernel (T : Set (∀ v, A v)) (U : Set V) :
    Setoid.ker (sectionMap T U) = obs T U := by
  apply Setoid.ext
  intro x y
  exact Subtype.ext_iff

/-- Each observation class determines exactly one genuine local section. -/
noncomputable def observationEquiv (T : Set (∀ v, A v)) (U : Set V) :
    Quotient (obs T U) ≃ ↥(localSections T U) := by
  let f : Quotient (obs T U) → ↥(localSections T U) :=
    Quotient.lift (sectionMap T U) fun x y h =>
      Setoid.ker_def.mp (section_kernel T U ▸ h)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro q r
    induction q using Quotient.inductionOn with
    | _ x =>
      induction r using Quotient.inductionOn with
      | _ y =>
        intro h
        apply Quotient.sound
        rw [← section_kernel]
        exact h
  · intro s
    obtain ⟨x, hx⟩ := section_surjective T U s
    exact ⟨Quotient.mk _ x, hx⟩

@[simp]
theorem observationEquiv_mk (T : Set (∀ v, A v)) (U : Set V) (x : T) :
    observationEquiv T U (Quotient.mk (obs T U) x) = sectionMap T U x :=
  rfl

theorem obs_refines (T : Set (∀ v, A v)) (h : U ⊆ W) : obs T W ≤ obs T U :=
  fun _ _ hxy => obs_iff.mpr fun v hv => obs_iff.mp hxy v (h hv)

/-- Restriction along a scope inclusion takes genuine sections to genuine sections. -/
def sectionRestrict (h : U ⊆ W) (s : ↥(localSections T W)) : ↥(localSections T U) :=
  ⟨Set.restrict₂ h s.val, by
    rw [← localSections_restrict₂ h T]
    exact ⟨s.val, s.property, rfl⟩⟩

theorem section_natural (h : U ⊆ W) (q : Quotient (obs T W)) :
    observationEquiv T U (Setoid.map_of_le (obs_refines T h) q) =
      sectionRestrict h (observationEquiv T W q) := by
  induction q using Quotient.inductionOn
  rfl

theorem obs_base_change_rel (h : T' ⊆ T) (x y : T') :
    (obs T' U).r x y ↔ (obs T U).r (Set.inclusion h x) (Set.inclusion h y) :=
  Iff.rfl

theorem obs_base_change (h : T' ⊆ T) (U : Set V) :
    obs T' U = Setoid.comap (Set.inclusion h) (obs T U) := by
  apply Setoid.ext
  exact obs_base_change_rel h

/-- Include the sections realized by a smaller feasible set. -/
def sectionInclusion (h : T' ⊆ T) (U : Set V) :
    ↥(localSections T' U) → ↥(localSections T U) :=
  Set.inclusion (Set.image_mono h)

/-- A change of feasible set induces the inclusion of the corresponding classes. -/
def observationInclusion (h : T' ⊆ T) (U : Set V) :
    Quotient (obs T' U) → Quotient (obs T U) :=
  Quotient.map' (Set.inclusion h) fun x y => (obs_base_change_rel h x y).mp

theorem section_base_change (h : T' ⊆ T) (q : Quotient (obs T' U)) :
    observationEquiv T U (observationInclusion h U q) =
      sectionInclusion h U (observationEquiv T' U q) := by
  induction q using Quotient.inductionOn
  rfl

theorem observationInclusion_injective (h : T' ⊆ T) (U : Set V) :
    Function.Injective (observationInclusion h U) := by
  intro q r hqr
  apply (observationEquiv T' U).injective
  apply Set.inclusion_injective (Set.image_mono h)
  change sectionInclusion h U (observationEquiv T' U q) =
    sectionInclusion h U (observationEquiv T' U r)
  simpa only [section_base_change] using congrArg (observationEquiv T U) hqr

/-- The joint observation classes are exactly the sections on the union. -/
noncomputable def joint_sections (T : Set (∀ v, A v)) (U W : Set V) :
    Quotient (obs T U ⊓ obs T W) ≃ ↥(localSections T (U ∪ W)) :=
  (Quotient.congrRight fun _ _ => by rw [obs_union]).trans (observationEquiv T (U ∪ W))

@[simp]
theorem joint_sections_mk (T : Set (∀ v, A v)) (U W : Set V) (x : T) :
    joint_sections T U W (Quotient.mk (obs T U ⊓ obs T W) x) =
      sectionMap T (U ∪ W) x :=
  rfl

theorem unique_information (T : Set (∀ v, A v)) (U : Set V) :
    (∀ s ∈ localSections T U, ∃! x : T, U.restrict x.val = s) ↔
      ∀ x y : T, x ≠ y → sectionMap T U x ≠ sectionMap T U y := by
  rw [all_sections_unique_iff, ← section_kernel, Setoid.ker_eq_bot_iff]
  constructor
  · intro h x y hxy heq
    exact hxy (h heq)
  · classical
    intro h x y heq
    by_contra hxy
    exact h x y hxy heq

/-- An empty feasible set realizes no sections. The uniqueness condition is vacuous. -/
theorem all_sections_unique_empty (U : Set V) :
    ∀ s ∈ localSections (∅ : Set (∀ v, A v)) U,
      ∃! x : (∅ : Set (∀ v, A v)), U.restrict x.val = s := by
  intro s hs
  obtain ⟨x, hx, _⟩ := mem_localSections.mp hs
  exact hx.elim

end STE.Operational
