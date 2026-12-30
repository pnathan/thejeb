import Ste.Operational.TaskData

/-!
# Independent task and data observations

Product partitions are the joint readings of task and data observations.
For an arbitrary joint partition, its slices give the coarsest independent
refinement. For action profiles those slices are the full task and data
profiles.
-/

namespace STE.Operational.TaskData

variable {T X A : Type*}

/-- Two tasks agree in every data slice of a joint partition. -/
def taskSlice (J : Setoid (T × X)) : Setoid T where
  r s t := ∀ x, J.r (s, x) (t, x)
  iseqv :=
    ⟨fun s x => J.refl (s, x), fun h x => J.symm (h x), fun h₁ h₂ x => J.trans (h₁ x) (h₂ x)⟩

/-- Two data agree in every task slice of a joint partition. -/
def dataSlice (J : Setoid (T × X)) : Setoid X where
  r x y := ∀ t, J.r (t, x) (t, y)
  iseqv :=
    ⟨fun x t => J.refl (t, x), fun h t => J.symm (h t), fun h₁ h₂ t => J.trans (h₁ t) (h₂ t)⟩

theorem prod_le_joint_iff (P : Setoid T) (Q : Setoid X) (J : Setoid (T × X)) :
    P.prod Q ≤ J ↔ P ≤ taskSlice J ∧ Q ≤ dataSlice J := by
  constructor
  · intro h
    exact ⟨fun _ _ hp x => h ⟨hp, Q.refl x⟩, fun _ _ hq t => h ⟨P.refl t, hq⟩⟩
  · rintro ⟨hP, hQ⟩ ⟨s, x⟩ ⟨t, y⟩ ⟨hst, hxy⟩
    exact J.trans (hP hst x) (hQ hxy t)

theorem greatest_refining_pair (J : Setoid (T × X)) :
    IsGreatest {pq : Setoid T × Setoid X | pq.1.prod pq.2 ≤ J} (taskSlice J, dataSlice J) :=
  ⟨(prod_le_joint_iff _ _ _).mpr ⟨le_rfl, le_rfl⟩, fun pq hpq =>
    (prod_le_joint_iff pq.1 pq.2 J).mp hpq⟩

theorem prod_mono {P P' : Setoid T} {Q Q' : Setoid X}
    (hP : P ≤ P') (hQ : Q ≤ Q') : P.prod Q ≤ P'.prod Q' :=
  fun _ _ h => ⟨hP h.1, hQ h.2⟩

theorem prod_le_prod_iff [Nonempty T] [Nonempty X]
    (P P' : Setoid T) (Q Q' : Setoid X) :
    P.prod Q ≤ P'.prod Q' ↔ P ≤ P' ∧ Q ≤ Q' := by
  obtain ⟨t⟩ := ‹Nonempty T›
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨fun h => ⟨fun _ _ hp => (h (Setoid.prod_apply.mpr ⟨hp, Q.refl x⟩)).1,
    fun _ _ hq => (h (Setoid.prod_apply.mpr ⟨P.refl t, hq⟩)).2⟩, fun h => prod_mono h.1 h.2⟩

/-- Order embedding of independent observations into joint observations. -/
def productEmbedding [Nonempty T] [Nonempty X] :
    Setoid T × Setoid X ↪o Setoid (T × X) :=
  OrderEmbedding.ofMapLEIff (fun pq => pq.1.prod pq.2) fun p q =>
    prod_le_prod_iff p.1 q.1 p.2 q.2

theorem prod_inf (P P' : Setoid T) (Q Q' : Setoid X) :
    (P ⊓ P').prod (Q ⊓ Q') = P.prod Q ⊓ P'.prod Q' := by
  apply Setoid.ext
  intro p q
  change (P.r p.1 q.1 ∧ P'.r p.1 q.1) ∧ (Q.r p.2 q.2 ∧ Q'.r p.2 q.2) ↔
    (P.r p.1 q.1 ∧ Q.r p.2 q.2) ∧ (P'.r p.1 q.1 ∧ Q'.r p.2 q.2)
  exact ⟨fun ⟨⟨hp, hp'⟩, hq, hq'⟩ => ⟨⟨hp, hq⟩, hp', hq'⟩,
    fun ⟨⟨hp, hq⟩, hp', hq'⟩ => ⟨⟨hp, hp'⟩, hq, hq'⟩⟩

theorem prod_sup (P P' : Setoid T) (Q Q' : Setoid X) :
    (P ⊔ P').prod (Q ⊔ Q') = P.prod Q ⊔ P'.prod Q' := by
  apply le_antisymm
  · let J := P.prod Q ⊔ P'.prod Q'
    have hl : P ≤ taskSlice J ∧ Q ≤ dataSlice J :=
      (prod_le_joint_iff P Q J).mp le_sup_left
    have hr : P' ≤ taskSlice J ∧ Q' ≤ dataSlice J :=
      (prod_le_joint_iff P' Q' J).mp le_sup_right
    exact (prod_le_joint_iff _ _ _).mpr ⟨sup_le hl.1 hr.1, sup_le hl.2 hr.2⟩
  · exact sup_le (prod_mono le_sup_left le_sup_left) (prod_mono le_sup_right le_sup_right)

/-- The joint reading reports the task class and the data class. -/
theorem product_observation (P : Setoid T) (Q : Setoid X) :
    Setoid.ker (fun p : T × X => (Quotient.mk P p.1, Quotient.mk Q p.2)) = P.prod Q := by
  apply Setoid.ext
  intro p q
  simp only [Setoid.ker_def, Prod.mk.injEq, Quotient.eq]
  rfl

variable (R : T → X → A → Prop)

/-- The action menu at a fully specified task–data pair. -/
def jointProfile (p : T × X) : Set A := {a | joint R p a}

theorem taskSlice_jointProfile :
    taskSlice (Setoid.ker (jointProfile R)) = tasksOn R Set.univ := by
  apply Setoid.ext
  intro s t
  change (∀ x, jointProfile R (s, x) = jointProfile R (t, x)) ↔ _
  rw [tasksOn, Setoid.ker_def]
  exact ⟨fun h => funext fun x => h x.val, fun h x => congrFun h ⟨x, Set.mem_univ x⟩⟩

theorem dataSlice_jointProfile :
    dataSlice (Setoid.ker (jointProfile R)) = dataFor R Set.univ := by
  apply Setoid.ext
  intro x y
  change (∀ t, jointProfile R (t, x) = jointProfile R (t, y)) ↔ _
  rw [dataFor, Setoid.ker_def]
  exact ⟨fun h => funext fun t => h t.val, fun h t => congrFun h ⟨t, Set.mem_univ t⟩⟩

theorem preserve_product_menu (P : Setoid T) (Q : Setoid X) :
    (∀ p, answers (joint R) (cell (P.prod Q) p) = jointProfile R p) ↔
      P ≤ tasksOn R Set.univ ∧ Q ≤ dataFor R Set.univ := by
  have h := preserve_menu R (P.prod Q)
  change (∀ p, answers (joint R) (cell (P.prod Q) p) = jointProfile R p) ↔
    P.prod Q ≤ Setoid.ker (jointProfile R) at h
  rw [h, prod_le_joint_iff, taskSlice_jointProfile, dataSlice_jointProfile]

theorem coarsest_preserving_pair :
    IsGreatest {pq : Setoid T × Setoid X |
      ∀ p, answers (joint R) (cell (pq.1.prod pq.2) p) = jointProfile R p}
      (tasksOn R Set.univ, dataFor R Set.univ) :=
  ⟨(preserve_product_menu R _ _).mpr ⟨le_rfl, le_rfl⟩, fun pq hpq =>
    (preserve_product_menu R pq.1 pq.2).mp hpq⟩

end STE.Operational.TaskData
