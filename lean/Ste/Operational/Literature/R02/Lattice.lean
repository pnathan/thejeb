import Ste.Operational.Literature.R02.Observations

/-!
# Relative complements of deterministic observations

The quotient reading realizes any partition. A relative complement is
obtained by joining one class of the finer partition from each class of
the coarser partition, with every remaining finer class kept separate.
-/

namespace STE.Operational.Shannon

variable {Ω : Type*}

/-- The observation that reports the class of its input realizes the given partition. -/
theorem quotient_kernel (P : Setoid Ω) : Setoid.ker (Quotient.mk P) = P :=
  Setoid.ext fun _ _ => ⟨Quotient.exact, Quotient.sound⟩

/-- A relative complement to `Q` in the interval from `P` to the trivial partition. -/
theorem relative_complement {P Q : Setoid Ω} (h : P ≤ Q) :
    ∃ Z : Setoid Ω, Z ⊓ Q = P ∧ Z ⊔ Q = ⊤ := by
  classical
  let f : Quotient P → Quotient Q := Setoid.map_of_le h
  have hf : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | _ x => exact ⟨Quotient.mk P x, rfl⟩
  let s : Quotient Q → Quotient P := fun q => Classical.choose (hf q)
  have hs (q : Quotient Q) : f (s q) = q := Classical.choose_spec (hf q)
  let label (a : Quotient P) : Option (Quotient P) :=
    if a = s (f a) then none else some a
  have label_chosen (q : Quotient Q) : label (s q) = none := by
    simp [label, hs]
  have label_eq {a b : Quotient P} (hab : f a = f b) (hle : label a = label b) : a = b := by
    by_cases ha : a = s (f a) <;> by_cases hb : b = s (f b)
    · exact ha.trans ((congrArg s hab).trans hb.symm)
    · simp only [label, if_pos ha, if_neg hb] at hle
      cases hle
    · simp only [label, if_neg ha, if_pos hb, Option.some_ne_none] at hle
    · simpa only [label, if_neg ha, if_neg hb, Option.some.injEq] using hle
  let Z := Setoid.ker (label ∘ Quotient.mk P)
  refine ⟨Z, ?_, ?_⟩
  · apply Setoid.ext
    intro x y
    rw [Setoid.inf_iff_and]
    exact ⟨fun ⟨hz, hq⟩ => Quotient.exact (label_eq (Quotient.sound hq) hz),
      fun hp => ⟨congrArg label (Quotient.sound hp), h hp⟩⟩
  · apply Setoid.eq_top_iff.mpr
    intro x y
    obtain ⟨u, hu⟩ := Quotient.exists_rep (s (Quotient.mk Q x))
    obtain ⟨v, hv⟩ := Quotient.exists_rep (s (Quotient.mk Q y))
    have hu' : Quotient.mk P u = s (Quotient.mk Q x) := hu
    have hv' : Quotient.mk P v = s (Quotient.mk Q y) := hv
    have hxu : Q.r x u := Quotient.exact ((congrArg f hu').trans (hs _)).symm
    have hvy : Q.r v y := Quotient.exact ((congrArg f hv').trans (hs _))
    have huv : Z.r u v := by
      change label (Quotient.mk P u) = label (Quotient.mk P v)
      rw [hu', hv', label_chosen, label_chosen]
    exact (Z ⊔ Q : Setoid Ω).trans ((show Q ≤ Z ⊔ Q from le_sup_right) hxu)
      ((Z ⊔ Q : Setoid Ω).trans ((show Z ≤ Z ⊔ Q from le_sup_left) huv)
        ((show Q ≤ Z ⊔ Q from le_sup_right) hvy))

namespace Fig2

/-- The second bit and parity give distinct complements of the first bit. -/
theorem complements_nonunique :
    Setoid.ker y ≠ Setoid.ker z ∧
      (Setoid.ker y ⊓ Setoid.ker x = ⊥ ∧ Setoid.ker y ⊔ Setoid.ker x = ⊤) ∧
      (Setoid.ker z ⊓ Setoid.ker x = ⊥ ∧ Setoid.ker z ⊔ Setoid.ker x = ⊤) := by
  refine ⟨?_, ?_, ?_⟩
  · intro he
    have hy : (Setoid.ker y).r (false, false) (true, false) := rfl
    rw [he] at hy
    exact Bool.false_ne_true hy
  · simpa only [inf_comm, sup_comm] using pair_laws xy
  · simpa only [inf_comm, sup_comm] using pair_laws xz

end Fig2

/-- A four-world witness to the failure of the modular law. -/
theorem nonmodular_example :
    ∃ P Q R : Setoid Fig2.World, P ≤ R ∧
      P ⊔ (Q ⊓ R) ≠ (P ⊔ Q) ⊓ R := by
  let P := Setoid.ker fun w : Fig2.World => (w.1, w.1 && w.2)
  let Q := Setoid.ker Fig2.y
  let R := Setoid.ker Fig2.x
  have hPR : P ≤ R := by
    intro u v huv
    change u.1 = v.1
    have he : (u.1, u.1 && u.2) = (v.1, v.1 && v.2) := huv
    exact (Prod.mk.inj he).1
  have hQR : Q ⊓ R = ⊥ := by
    change Setoid.ker Fig2.y ⊓ Setoid.ker Fig2.x = ⊥
    rw [inf_comm]
    exact (Fig2.pair_laws Fig2.xy).1
  have hPQ : P ⊔ Q = ⊤ := by
    apply Setoid.eq_top_iff.mpr
    have hp : P ≤ P ⊔ Q := le_sup_left
    have hq : Q ≤ P ⊔ Q := le_sup_right
    have connected (w : Fig2.World) : (P ⊔ Q : Setoid Fig2.World).r w (false, false) :=
      (P ⊔ Q : Setoid Fig2.World).trans (hq (show Q.r w (false, w.2) from rfl))
        (hp (show P.r (false, w.2) (false, false) from rfl))
    exact fun u v => (P ⊔ Q : Setoid Fig2.World).trans (connected u)
      ((P ⊔ Q : Setoid Fig2.World).symm (connected v))
  refine ⟨P, Q, R, hPR, ?_⟩
  rw [hQR, hPQ, sup_bot_eq, top_inf_eq]
  intro he
  have h : R.r (true, false) (true, true) := rfl
  rw [← he] at h
  exact Bool.false_ne_true (congrArg Prod.snd h)

end STE.Operational.Shannon
