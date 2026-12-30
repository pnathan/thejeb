import Ste.RepresentationBounds
import Ste.VariablePresheaf

/-! Fooling certificates under restriction to observed coordinates.
All local tables are genuine projections of the same relation T.
No finiteness assumption is required for monotonicity. -/

namespace STE.ScopeFooling

open Set

variable {V : Type*} {A : V → Type*}
variable {T F : Set (∀ v, A v)} {U W : Set V}

/-- A fixed family of worlds is separated by the rectangles on U.
In particular its points have distinct restrictions on U. -/
def Witness (T : Set (∀ v, A v)) (U : Set V) (F : Set (∀ v, A v)) : Prop :=
  F ⊆ T ∧ ∀ R, IsRectangle R → R ⊆ localSections T U →
    ∀ x ∈ F, ∀ y ∈ F, U.restrict x ∈ R → U.restrict y ∈ R → x = y

theorem witness_iff :
    Witness T U F ↔ F ⊆ T ∧ InjOn U.restrict F ∧
      IsFoolingSet (localSections T U) (U.restrict '' F) := by
  constructor
  · rintro ⟨hF, h⟩
    refine ⟨hF, ?_, image_mono hF, ?_⟩
    · intro x hx y hy hxy
      exact h _ (isRectangle_singleton (U.restrict y))
        (singleton_subset_iff.mpr (restrict_mem_localSections U (hF hy)))
        x hx y hy hxy rfl
    · rintro R hr hs _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h1 h2
      exact congrArg U.restrict (h R hr hs x hx y hy h1 h2)
  · rintro ⟨hF, hi, hf⟩
    exact ⟨hF, fun R hr hs x hx y hy h1 h2 =>
      hi hx hy (hf.2 R hr hs _ (mem_image_of_mem _ hx)
        _ (mem_image_of_mem _ hy) h1 h2)⟩

/-- A nonempty product table projects to a product table. -/
theorem restrict_rectangle (h : U ⊆ W) {R : Set (∀ v : W, A v)}
    (hr : IsRectangle R) (hne : R.Nonempty) :
    IsRectangle (Set.restrict₂ (π := A) h '' R) := by
  classical
  obtain ⟨P,rfl⟩ := hr
  obtain ⟨x,hx⟩ := hne
  refine ⟨fun v => P ⟨v.val, h v.property⟩, ?_⟩
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact mem_univ_pi.mpr fun v => mem_univ_pi.mp hz ⟨v.val,h v.property⟩
  · intro hy
    let z : ∀ v : W, A v := fun v =>
      if hv : v.val ∈ U then y ⟨v.val,hv⟩ else x v
    refine ⟨z, mem_univ_pi.mpr fun v => ?_, ?_⟩
    · by_cases hv : v.val ∈ U
      · simp only [z, dif_pos hv]
        exact mem_univ_pi.mp hy ⟨v.val,hv⟩
      · simp only [z, dif_neg hv]
        exact mem_univ_pi.mp hx v
    · funext v
      simp only [Set.restrict₂, z, dif_pos v.property]

/-- Once visible, the very same witness works on every larger scope. -/
theorem Witness.mono (hw : Witness T U F) (h : U ⊆ W) : Witness T W F := by
  refine ⟨hw.1, ?_⟩
  intro R hr hs x hx y hy h1 h2
  have sub := Set.image_mono (f := Set.restrict₂ (π := A) h) hs
  rw [localSections_restrict₂ h T] at sub
  exact hw.2 _ (restrict_rectangle h hr ⟨_,h1⟩) sub x hx y hy
    ⟨_,h1,rfl⟩ ⟨_,h2,rfl⟩

/-- Each local fooling set lifts to equally many full representatives. -/
theorem lift_fooling {G : Set (∀ v : U, A v)}
    (hg : IsFoolingSet (localSections T U) G) :
    ∃ F, Witness T U F ∧ F.encard = G.encard := by
  have hs : SurjOn U.restrict T G := hg.1
  obtain ⟨F,hF,hi,he⟩ := hs.exists_subset_injOn_image_eq
  refine ⟨F,witness_iff.mpr ⟨hF,hi,he.symm ▸ hg⟩, ?_⟩
  exact hi.encard_image.symm.trans (congrArg Set.encard he)

theorem Witness.bound (hw : Witness T U F) :
    F.encard ≤ foolingNumber (localSections T U) := by
  obtain ⟨_,hi,hf⟩ := witness_iff.mp hw
  exact hi.encard_image.symm.le.trans hf.le_foolingNumber

theorem profile_mono (T : Set (∀ v, A v)) (h : U ⊆ W) :
    foolingNumber (localSections T U) ≤ foolingNumber (localSections T W) := by
  refine iSup₂_le fun G hg => ?_
  obtain ⟨F,hw,he⟩ := lift_fooling (T := T) (U := U) hg
  exact he.symm.le.trans (hw.mono h).bound

/-- The same representatives form a fooling set for the full relation. -/
theorem Witness.global (hw : Witness T U F) : IsFoolingSet T F := by
  refine ⟨hw.1, ?_⟩
  rintro R ⟨P,rfl⟩ hs x hx y hy h1 h2
  classical
  let S : Set (∀ v : U, A v) := Set.univ.pi fun v => P v.val
  have hS : S ⊆ localSections T U := by
    intro z hz
    let w : ∀ v, A v := fun v => if hv : v ∈ U then z ⟨v,hv⟩ else x v
    refine ⟨w,hs (mem_univ_pi.mpr fun v => ?_),?_⟩
    · by_cases hv : v ∈ U
      · simp only [w, dif_pos hv]
        exact mem_univ_pi.mp hz ⟨v,hv⟩
      · simp only [w, dif_neg hv]
        exact mem_univ_pi.mp h1 v
    · funext v
      simp only [Set.restrict, w, dif_pos v.property]
  exact hw.2 S ⟨_,rfl⟩ hS x hx y hy
    (mem_univ_pi.mpr fun v => mem_univ_pi.mp h1 v.val)
    (mem_univ_pi.mpr fun v => mem_univ_pi.mp h2 v.val)

theorem profile_global_bound (T : Set (∀ v, A v)) (U : Set V) :
    foolingNumber (localSections T U) ≤ rectCoverNumber T := by
  apply le_trans _ (foolingNumber_le_rectCoverNumber T)
  refine iSup₂_le fun G hg => ?_
  obtain ⟨F,hw,he⟩ := lift_fooling (T := T) (U := U) hg
  exact he.symm.le.trans hw.global.le_foolingNumber

/-- A different certificate is allowed at each scope. -/
def Above (T : Set (∀ v, A v)) (k d : ℕ) : Prop :=
  ∀ U : Set V, d ≤ U.ncard → ∃ F, Witness T U F ∧ (k : ℕ∞) ≤ F.encard

/-- On a finite ground set, one layer suffices to certify every larger layer. -/
theorem above_iff_layer [Finite V] (T : Set (∀ v, A v)) (k d : ℕ) :
    Above T k d ↔ ∀ U : Set V, U.ncard = d →
      ∃ F, Witness T U F ∧ (k : ℕ∞) ≤ F.encard := by
  constructor
  · exact fun h U he => h U he.ge
  · intro h W hw
    obtain ⟨U,sub,he⟩ := Set.exists_subset_card_eq hw
    obtain ⟨F,hF,hk⟩ := h U he
    exact ⟨F,hF.mono sub,hk⟩

/-- A successful layer and a single failure one level below give the exact
threshold, provided that the successful layer is actually present. -/
theorem sharp_threshold [Finite V] {k d : ℕ}
    (size : d + 1 ≤ (Set.univ : Set V).ncard)
    (success : ∀ U : Set V, U.ncard = d + 1 →
      ∃ F, Witness T U F ∧ (k : ℕ∞) ≤ F.encard)
    (failure : ∃ W : Set V, W.ncard = d ∧
      ¬ ∃ F, Witness T W F ∧ (k : ℕ∞) ≤ F.encard) :
    (∀ n : ℕ, Above T k n ↔ d + 1 ≤ n) ∧ (k : ℕ∞) ≤ rectCoverNumber T := by
  have good := (above_iff_layer T k (d + 1)).mpr success
  obtain ⟨W,hW,bad⟩ := failure
  constructor
  · intro n
    constructor
    · intro hn
      by_contra! h
      exact bad (hn W (by omega))
    · exact fun h U hu => good U (h.trans hu)
  · obtain ⟨F,hF,hk⟩ := good Set.univ size
    exact hk.trans (hF.global.le_foolingNumber.trans (foolingNumber_le_rectCoverNumber T))

/-- Encode faces as binary membership functions. -/
def faceWorlds (D : Set (Set V)) : Set (V → Prop) := {x | {v | x v} ∈ D}

/-- A finite nonface is detected by adding one vertex to a face. -/
private theorem crossing {D : Set (Set V)} (h0 : ∅ ∈ D) (hu : U.Finite) (h : U ∉ D) :
    ∃ s ∈ D, ∃ a : V, a ∉ s ∧ insert a s ⊆ U ∧ insert a s ∉ D := by
  induction U, hu using Set.Finite.induction_on with
  | empty => exact (h h0).elim
  | @insert a s ha _ ih =>
    by_cases hs : s ∈ D
    · exact ⟨s,hs,a,ha,Subset.rfl,h⟩
    · obtain ⟨t,ht,b,hb,sub,hn⟩ := ih hs
      exact ⟨t,ht,b,hb,sub.trans (Set.subset_insert a s),hn⟩

/-- Universality at target two. Every finite simplicial complex on V with
all singleton vertices is exactly the family of scopes failing to separate
even two points, for the binary relation of its faces. -/
theorem realize_failure_complex [Finite V] (D : Set (Set V))
    (h0 : ∅ ∈ D) (hv : ∀ v : V, {v} ∈ D)
    (down : ∀ {s t : Set V}, s ⊆ t → t ∈ D → s ∈ D) (U : Set V) :
    U ∈ D ↔ ¬ (2 ≤ foolingNumber (localSections (faceWorlds D) U)) := by
  classical
  constructor
  · intro hu
    have full : localSections (faceWorlds D) U = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      let x : V → Prop := fun v => ∃ h : v ∈ U, y ⟨v,h⟩
      refine ⟨x,down (t := U) (fun _ h => h.choose) hu,?_⟩
      funext v
      exact propext ⟨fun ⟨_,h⟩ => h, fun h => ⟨v.property,h⟩⟩
    rw [full]
    have bound : foolingNumber (Set.univ : Set (U → Prop)) ≤ 1 := by
      refine iSup₂_le fun G hg => Set.encard_le_one_iff.mpr ?_
      exact fun x y hx hy => hg.2 _ isRectangle_univ (Subset.rfl) x hx y hy
        (Set.mem_univ _) (Set.mem_univ _)
    exact fun ht => (by decide : ¬ (2 : ℕ∞) ≤ 1) (ht.trans bound)
  · contrapose!
    intro hu
    obtain ⟨s,hs,a,ha,sub,hn⟩ := crossing h0 (Set.toFinite U) hu
    let x : V → Prop := fun v => v ∈ s
    let y : V → Prop := fun v => v ∈ ({a} : Set V)
    have ne : x ≠ y := fun eq => ha ((congrFun eq a).mpr rfl)
    have apart : ∀ R, IsRectangle R → R ⊆ localSections (faceWorlds D) U →
        U.restrict x ∈ R → U.restrict y ∈ R → False := by
      rintro R ⟨P,rfl⟩ hr hx hy
      let z : U → Prop := fun v => if v.val = a then y v.val else x v.val
      have hz : z ∈ Set.univ.pi P := by
        refine Set.mem_univ_pi.mpr fun v => ?_
        by_cases e : v.val = a
        · simp only [z,if_pos e]
          exact Set.mem_univ_pi.mp hy v
        · simp only [z,if_neg e]
          exact Set.mem_univ_pi.mp hx v
      obtain ⟨w,hw,he⟩ := hr hz
      apply hn
      apply down (t := {v | w v}) _ hw
      intro v h
      change w v
      change U.restrict w ⟨v, sub h⟩
      rw [he]
      by_cases e : v = a
      · simp [z,y,e]
      · simpa [z,x,e] using (Set.mem_insert_iff.mp h).resolve_left e
    have hw : Witness (faceWorlds D) U {x,y} := by
      refine ⟨Set.insert_subset hs (Set.singleton_subset_iff.mpr (hv a)),?_⟩
      rintro R hr sub' f (rfl | hf) g (rfl | hg) h1 h2
      · rfl
      · rw [Set.mem_singleton_iff] at hg
        subst g
        exact (apart R hr sub' h1 h2).elim
      · rw [Set.mem_singleton_iff] at hf
        subst f
        exact (apart R hr sub' h2 h1).elim
      · exact (Set.mem_singleton_iff.mp hf).trans (Set.mem_singleton_iff.mp hg).symm
    exact (Set.encard_pair ne).symm.le.trans hw.bound

end STE.ScopeFooling
