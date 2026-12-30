import Ste.Operational.Literature.R02.Observations

/-! Shannon's deterministic cube of subsets of three independent bits. -/
namespace STE.Operational.Shannon.Fig1

open scoped Classical
variable {V : Type*}

abbrev World (V : Type*) := V → Bool

def reading (U : Set V) : Setoid (World V) := Setoid.ker U.restrict

theorem reading_iff (U : Set V) (x y : World V) :
    (reading U).r x y ↔ ∀ v ∈ U, x v = y v := by
  change U.restrict x = U.restrict y ↔ _
  exact ⟨fun h v hv => congrFun h ⟨v,hv⟩, fun h => funext fun v => h v v.property⟩

theorem reading_order (U W : Set V) : reading U ≤ reading W ↔ W ⊆ U := by
  constructor
  · intro h v hv
    by_contra hn
    let x : World V := fun _ => false
    let y : World V := fun i => if i = v then true else false
    have he : (reading U).r x y := reading_iff U x y |>.mpr (by
      intro i hi
      have : i ≠ v := fun e => hn (e ▸ hi)
      simp [x, y, this])
    have bad := (reading_iff W x y).mp (h he) v hv
    simp [x,y] at bad
  · intro h x y hxy
    exact reading_iff W x y |>.mpr (fun v hv => (reading_iff U x y).mp hxy v (h hv))

theorem reading_injective : Function.Injective (reading : Set V → Setoid (World V)) := by
  intro U W h
  apply Set.Subset.antisymm
  · exact (reading_order W U).mp (le_of_eq h.symm)
  · exact (reading_order U W).mp (le_of_eq h)

theorem reading_union (U W : Set V) : reading (U ∪ W) = reading U ⊓ reading W := by
  apply Setoid.ext
  intro x y
  rw [reading_iff]
  change (∀ v ∈ U ∪ W, x v = y v) ↔ (reading U).r x y ∧ (reading W).r x y
  rw [reading_iff, reading_iff]
  exact ⟨fun h => ⟨fun v hv => h v (Or.inl hv), fun v hv => h v (Or.inr hv)⟩,
    fun h v hv => hv.elim (h.1 v) (h.2 v)⟩

theorem reading_inter (U W : Set V) : reading (U ∩ W) = reading U ⊔ reading W := by
  apply le_antisymm
  · intro x y hxy
    let z : World V := fun v => if v ∈ U then x v else y v
    have hx : (reading U).r x z := (reading_iff U x z).mpr (by
      intro v hv
      simp [z,hv])
    have hy : (reading W).r z y := (reading_iff W z y).mpr (by
      intro v hv
      by_cases hu : v ∈ U
      · simpa [z,hu] using (reading_iff (U ∩ W) x y).mp hxy v ⟨hu,hv⟩
      · simp [z,hu])
    exact (reading U ⊔ reading W).trans'
      ((show reading U ≤ reading U ⊔ reading W from le_sup_left) hx)
      ((show reading W ≤ reading U ⊔ reading W from le_sup_right) hy)
  · exact sup_le ((reading_order U (U ∩ W)).mpr Set.inter_subset_left)
      ((reading_order W (U ∩ W)).mpr Set.inter_subset_right)

/-- The eight scope readings are eight distinct partitions of the full cube. -/
theorem eight_distinct :
    (Set.range (reading : Set (Fin 3) → Setoid (World (Fin 3)))).ncard = 8 := by
  rw [Set.ncard_range_of_injective reading_injective, Nat.card_eq_fintype_card, Fintype.card_set]
  decide

end STE.Operational.Shannon.Fig1
