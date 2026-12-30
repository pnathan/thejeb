import Ste.InfoTopology
import Ste.VariablePresheaf

/-!
Two facts about finite information, in the repository's Setoid order.
The first part works for arbitrary sets and dependent alphabets.
The second part uses the finite partition rank of Ste.PartitionRank.
-/

namespace STE.Observation

variable {V : Type*} {A : V → Type*} {T : Set (∀ v, A v)}

/-- Two feasible worlds give the same section on the observed scope. -/
def obs (T : Set (∀ v, A v)) (U : Set V) : Setoid T :=
  Setoid.ker (fun x : T => U.restrict x.val)

theorem obs_iff {U : Set V} {x y : T} :
    (obs T U).r x y ↔ ∀ v ∈ U, x.val v = y.val v := by
  change U.restrict x.val = U.restrict y.val ↔ _
  exact ⟨fun h v hv => congrFun h ⟨v, hv⟩, fun h => funext fun v => h v.val v.property⟩

/-- Combining observations realizes joint information. -/
theorem obs_union (T : Set (∀ v, A v)) (U W : Set V) :
    obs T (U ∪ W) = obs T U ⊓ obs T W := by
  apply Setoid.ext
  intro x y
  change (obs T (U ∪ W)).r x y ↔ (obs T U).r x y ∧ (obs T W).r x y
  simp only [obs_iff, Set.mem_union]
  exact ⟨fun h => ⟨fun v hv => h v (.inl hv), fun v hv => h v (.inr hv)⟩,
    fun h v hv => hv.elim (h.1 v) (h.2 v)⟩

/-- A genuine section has a unique extension within T exactly when its
observation fiber is a singleton. This statement quantifies over all sections. -/
theorem all_sections_unique_iff (T : Set (∀ v, A v)) (U : Set V) :
    (∀ s ∈ localSections T U, ∃! x : T, U.restrict x.val = s) ↔ obs T U = ⊥ := by
  unfold obs
  rw [Setoid.ker_eq_bot_iff]
  constructor
  · intro h x y hxy
    obtain ⟨z,_,hz⟩ := h _ (restrict_mem_localSections U y.property)
    exact (hz x hxy).trans (hz y rfl).symm
  · rintro h _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩, rfl, fun _ hy => h hy⟩

/-- Common deterministic information includes the overlap, possibly strictly. -/
theorem common_le_overlap (T : Set (∀ v, A v)) (U W : Set V) :
    obs T U ⊔ obs T W ≤ obs T (U ∩ W) :=
  sup_le (fun _ _ h => obs_iff.mpr fun v hv => obs_iff.mp h v hv.1)
    (fun _ _ h => obs_iff.mpr fun v hv => obs_iff.mp h v hv.2)

/-- Each compatible pair of genuine sections has a joint witness.
The two scopes need not exhaust the ambient variable set. -/
def PairGlues (T : Set (∀ v, A v)) (U W : Set V) : Prop :=
  ∀ s ∈ localSections T U, ∀ t ∈ localSections T W,
    (∀ v (hu : v ∈ U) (hw : v ∈ W), s ⟨v, hu⟩ = t ⟨v, hw⟩) →
      ∃ f ∈ T, U.restrict f = s ∧ W.restrict f = t

/-- One intermediate world suffices to witness a step through both relations. -/
def Step {α : Type*} (P Q : Setoid α) (x y : α) : Prop :=
  ∃ z, P.r x z ∧ Q.r z y

theorem pairGlues_iff_step (T : Set (∀ v, A v)) (U W : Set V) :
    PairGlues T U W ↔ ∀ x y : T, (obs T (U ∩ W)).r x y →
      Step (obs T U) (obs T W) x y := by
  constructor
  · intro h x y hxy
    obtain ⟨f,hf,hU,hW⟩ := h _ (restrict_mem_localSections U x.property)
      _ (restrict_mem_localSections W y.property)
      (fun v hu hw => obs_iff.mp hxy v ⟨hu,hw⟩)
    exact ⟨⟨f,hf⟩, hU.symm, hW⟩
  · rintro h _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hs
    obtain ⟨z,hU,hW⟩ := h ⟨x,hx⟩ ⟨y,hy⟩
      (obs_iff.mpr fun v hv => hs v hv.1 hv.2)
    exact ⟨z.val,z.property, (obs T U).symm' hU, hW⟩

variable {α : Type*}

/-- Commutation means the two ways of composing the relations agree. -/
def CommuteRel (P Q : Setoid α) : Prop :=
  ∀ x y, Step P Q x y ↔ Step Q P x y

theorem step_le_sup (P Q : Setoid α) {x y : α} (h : Step P Q x y) :
    (P ⊔ Q : Setoid α).r x y := by
  obtain ⟨z,hx,hy⟩ := h
  exact (P ⊔ Q : Setoid α).trans
    ((show P ≤ P ⊔ Q from le_sup_left) hx)
    ((show Q ≤ P ⊔ Q from le_sup_right) hy)

theorem sup_le_step (P Q : Setoid α) (h : CommuteRel P Q) {x y : α}
    (hxy : (P ⊔ Q : Setoid α).r x y) : Step P Q x y := by
  let R : Setoid α := {
    r := Step P Q
    iseqv := {
      refl := fun a => ⟨a,P.refl' a,Q.refl' a⟩
      symm := by
        rintro a b ⟨z,ha,hb⟩
        exact (h b a).mpr ⟨z,Q.symm' hb,P.symm' ha⟩
      trans := by
        rintro a b c ⟨z,haz,hzb⟩ ⟨w,hbw,hwc⟩
        obtain ⟨u,hzu,huw⟩ := (h z w).mpr ⟨b,hzb,hbw⟩
        exact ⟨u,P.trans' haz hzu,Q.trans' huw hwc⟩ } }
  have hp : P ≤ R := fun _ b hab => ⟨b,hab,Q.refl' b⟩
  have hq : Q ≤ R := fun a _ hab => ⟨a,P.refl' a,hab⟩
  exact (show P ⊔ Q ≤ R from sup_le hp hq) hxy

/-- Two obstructions to gluing: extra common information and noncommutation. -/
theorem pairGlues_iff_common_and_commute (T : Set (∀ v, A v)) (U W : Set V) :
    PairGlues T U W ↔
      obs T U ⊔ obs T W = obs T (U ∩ W) ∧ CommuteRel (obs T U) (obs T W) := by
  rw [pairGlues_iff_step]
  constructor
  · intro h
    have eq : obs T U ⊔ obs T W = obs T (U ∩ W) :=
      le_antisymm (common_le_overlap T U W) (fun x y hxy => step_le_sup _ _ (h x y hxy))
    refine ⟨eq, fun x y => ?_⟩
    have f : ∀ a b : T, Step (obs T U) (obs T W) a b →
        (obs T (U ∩ W)).r a b :=
      fun _ _ hab => common_le_overlap T U W (step_le_sup _ _ hab)
    constructor
    · intro hxy
      obtain ⟨z,hy,hx⟩ := h y x ((obs T (U ∩ W)).symm' (f x y hxy))
      exact ⟨z,(obs T W).symm' hx,(obs T U).symm' hy⟩
    · rintro ⟨z,hx,hy⟩
      exact h x y ((obs T (U ∩ W)).symm
        (f y x ⟨z,(obs T U).symm' hy,(obs T W).symm' hx⟩))
  · rintro ⟨heq,h⟩ x y hxy
    rw [← heq] at hxy
    exact sup_le_step _ _ h hxy

end STE.Observation

namespace STE.PartitionRank

variable {α : Type*} [Fintype α]

/-- The slack in rank submodularity. For the simple bipartite incidence graph
this is the number of edges outside a spanning forest. -/
noncomputable def rankSlack (P R : Setoid α) : ℕ :=
  rank P + rank R - (rank (P ⊔ R) + rank (P ⊓ R))

theorem rankSlack_eq_blockCount (P R : Setoid α) :
    rankSlack P R = blockCount (P ⊓ R) + blockCount (P ⊔ R) -
      (blockCount P + blockCount R) := by
  have h1 := blockCount_le_card P
  have h2 := blockCount_le_card R
  have h3 := blockCount_le_card (P ⊓ R)
  have h4 := blockCount_le_card (P ⊔ R)
  unfold rankSlack rank
  omega

/-- Exact distance penalty for passing through the joint observation. -/
theorem joint_detour (P R : Setoid α) :
    shannonDist P (P ⊓ R) + shannonDist (P ⊓ R) R =
      shannonDist P R + 2 * rankSlack P R := by
  have h1 := rank_le_rank (show P ⊓ R ≤ P from inf_le_left)
  have h2 := rank_le_rank (show P ⊓ R ≤ R from inf_le_right)
  have h4 := rank_le_rank_sup_left P R
  have h5 := rank_le_rank_sup_right P R
  have h6 := rank_submodular P R
  simp only [shannonDist, sup_eq_left.mpr (show P ⊓ R ≤ P from inf_le_left), sup_eq_right.mpr
    (show P ⊓ R ≤ R from inf_le_right), rankSlack]
  omega

/-- Half the triangle excess splits into three nonnegative integer defects. -/
theorem triangle_defects (P Q R : Setoid α) :
    shannonDist P Q + shannonDist Q R = shannonDist P R + 2 *
      ((rank ((P ⊔ Q) ⊔ (Q ⊔ R)) - rank (P ⊔ R)) +
       (rank ((P ⊔ Q) ⊓ (Q ⊔ R)) - rank Q) +
       rankSlack (P ⊔ Q) (Q ⊔ R)) := by
  have h1 := rank_le_rank_sup_left P Q
  have h2 := rank_le_rank_sup_right P Q
  have h3 := rank_le_rank_sup_left Q R
  have h4 := rank_le_rank_sup_right Q R
  have h5 := rank_le_rank_sup_left P R
  have h6 := rank_le_rank_sup_right P R
  have h7 := rank_le_rank (show P ⊔ R ≤ (P ⊔ Q) ⊔ (Q ⊔ R) from
    sup_le_sup le_sup_left le_sup_right)
  have h8 := rank_le_rank (show Q ≤ (P ⊔ Q) ⊓ (Q ⊔ R) from le_inf le_sup_right le_sup_left)
  have h9 := rank_submodular (P ⊔ Q) (Q ⊔ R)
  unfold shannonDist rankSlack
  omega

/-- Complete the necessary conditions of le_sup_of_aligned. -/
theorem aligned_iff_zero_slack (P Q R : Setoid α) :
    shannonDist P Q + shannonDist Q R = shannonDist P R ↔
    Q ≤ P ⊔ R ∧ Q = (P ⊔ Q) ⊓ (Q ⊔ R) ∧ rankSlack (P ⊔ Q) (Q ⊔ R) = 0 := by
  have ht := triangle_defects P Q R
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := le_sup_of_aligned h
    exact ⟨h₁,h₂,by omega⟩
  · rintro ⟨h₁,h₂,h₃⟩
    have he : (P ⊔ Q) ⊔ (Q ⊔ R) = P ⊔ R :=
      le_antisymm (sup_le (sup_le le_sup_left h₁) (sup_le h₁ le_sup_right))
        (sup_le_sup le_sup_left le_sup_right)
    rw [he, ← h₂, h₃] at ht
    omega

end STE.PartitionRank
