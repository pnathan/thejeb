import Ste.Operational.Literature.R21.Marginal

/-!
# Shannon entropy on the full finite simplex

Entropy uses natural logarithms. The contribution of a zero-weight outcome
is zero. Conditional averaging includes only positive conditioning events,
as in Vigneaux v4, §4.2, Eq. (42) at α = 1.
-/

noncomputable section

namespace STE.Operational.R21.Law

open Finset

/-- The contribution of one outcome of probability `r` to Shannon entropy. -/
def entropyTerm (r : ℝ) : ℝ := if r = 0 then 0 else -(r * Real.log r)

@[simp] theorem entropyTerm_zero : entropyTerm 0 = 0 := by simp [entropyTerm]

theorem entropyTerm_eq (r : ℝ) : entropyTerm r = -(r * Real.log r) := by
  unfold entropyTerm
  split
  · rename_i h
    rw [h, zero_mul, neg_zero]
  · rfl

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

/-- Entropy in nats, including all zero-weight outcomes. -/
def entropy (p : Law X) : ℝ := ∑ x, entropyTerm (p.w x)

theorem entropy_eq (p : Law X) : p.entropy = -∑ x, p.w x * Real.log (p.w x) := by
  simp only [entropy, entropyTerm_eq, sum_neg_distrib]

/-- A positive Shannon law is also a law on the full simplex. -/
def ofShannon (p : STE.Operational.Shannon.Law X) : Law X :=
  ⟨p.w, fun x => (p.pos x).le, p.total⟩

theorem push_expectation [DecidableEq Y] (p : Law X) (f : X → Y) (g : Y → ℝ) :
    ∑ y, (p.push f).w y * g y = ∑ x, p.w x * g (f x) := by
  simp only [push, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- The marginal entropy of a finite reading is its mean surprise on the original carrier. -/
theorem push_entropy_eq [DecidableEq Y] (p : Law X) (f : X → Y) :
    (p.push f).entropy = -∑ x, p.w x * Real.log ((p.push f).w (f x)) := by
  rw [entropy_eq, push_expectation]

theorem push_mass_ofShannon [DecidableEq Y] (p : STE.Operational.Shannon.Law X)
    (f : X → Y) (x : X) :
    ((ofShannon p).push f).w (f x) = p.mass (Setoid.ker f) x := by
  classical
  simp only [push, ofShannon, STE.Operational.Shannon.Law.mass,
    STE.Operational.Shannon.Law.block, sum_filter]
  apply sum_congr rfl
  intro y _
  by_cases h : f y = f x
  · have hk : (Setoid.ker f) x y := h.symm
    rw [if_pos h, if_pos hk]
  · have hk : ¬ (Setoid.ker f) x y := fun he => h (Setoid.ker_def.mp he).symm
    rw [if_neg h, if_neg hk]

/-- Agreement with the R02 entropy of the partition induced by a finite reading. -/
theorem entropy_push_ofShannon [DecidableEq Y] (p : STE.Operational.Shannon.Law X)
    (f : X → Y) : ((ofShannon p).push f).entropy = p.H (Setoid.ker f) := by
  rw [push_entropy_eq]
  simp only [push_mass_ofShannon]
  rfl

private theorem entropyTerm_split {r m : ℝ} (hr : 0 ≤ r) (hm : 0 < m) :
    entropyTerm r = r * (-Real.log m) + m * entropyTerm (r / m) := by
  rcases hr.eq_or_lt with hz | hp
  · simp [← hz]
  · rw [entropyTerm_eq, entropyTerm_eq, Real.log_div hp.ne' hm.ne']
    field_simp
    ring

private theorem weight_le_marginal [DecidableEq Y] (p : Law X) (f : X → Y) (x : X) :
    p.w x ≤ (p.push f).w (f x) := by
  unfold push
  calc
    _ = if f x = f x then p.w x else 0 := by simp
    _ ≤ _ := single_le_sum (f := fun y : X => if f y = f x then p.w y else 0) (fun y _ => by
        split
        · exact p.nonneg y
        · exact le_rfl) (mem_univ x)

private theorem fiber_entropy [DecidableEq Y] (p : Law X) (f : X → Y) (y : Y) :
    (∑ x, if f x = y then entropyTerm (p.w x) else 0) =
      entropyTerm ((p.push f).w y) +
        if h : 0 < (p.push f).w y then (p.push f).w y * (p.given f y h).entropy else 0 := by
  split
  · rename_i h
    let m := (p.push f).w y
    calc
      _ = ∑ x, ((if f x = y then p.w x else 0) * (-Real.log m) +
        m * entropyTerm ((p.given f y h).w x)) := by
        apply sum_congr rfl
        intro x _
        by_cases hx : f x = y
        · simpa [given, hx, m] using entropyTerm_split (p.nonneg x) h
        · simp [given, hx]
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, ← mul_sum]
        change m * (-Real.log m) + m * (p.given f y h).entropy = _
        rw [entropyTerm_eq]
        ring
  · rename_i h
    have hz : (p.push f).w y = 0 := le_antisymm (le_of_not_gt h) ((p.push f).nonneg y)
    rw [hz, entropyTerm_zero, add_zero]
    apply sum_eq_zero
    intro x _
    by_cases hx : f x = y
    · have hw : p.w x ≤ 0 := (weight_le_marginal p f x).trans_eq (hx.symm ▸ hz)
      simp [hx, le_antisymm hw (p.nonneg x)]
    · simp [hx]

/-- The zero-inclusive finite entropy chain rule for a reading of the outcome. -/
theorem finite_chain [DecidableEq Y] (p : Law X) (f : X → Y) :
    p.entropy = (p.push f).entropy + act f entropy p := by
  calc
    _ = ∑ y, ∑ x, if f x = y then entropyTerm (p.w x) else 0 := by
      rw [sum_comm]
      simp [entropy]
    _ = _ := by
      simp only [fiber_entropy, sum_add_distrib, entropy, act]

/-- The positive support carries the same total mass as the full simplex law. -/
def supportLaw (p : Law X) : STE.Operational.Shannon.Law {x // 0 < p.w x} where
  w x := p.w x.val
  pos x := x.property
  total := by
    rw [← sum_subtype (univ.filter (fun x => 0 < p.w x)) (by simp) p.w, ← p.total]
    exact sum_subset (filter_subset _ _) fun x _ hx =>
      le_antisymm (le_of_not_gt fun hp => hx (mem_filter.mpr ⟨mem_univ _, hp⟩)) (p.nonneg x)

/-- Removing the zero-weight outcomes commutes with pushforward along a reading. -/
theorem push_supportLaw [DecidableEq Y] (p : Law X) (f : X → Y) :
    (ofShannon p.supportLaw).push (f ∘ Subtype.val) = p.push f := by
  apply ext_weights
  intro y
  change (∑ x : {x // 0 < p.w x}, if f x.val = y then p.w x.val else 0) =
    ∑ x, if f x = y then p.w x else 0
  rw [← sum_subtype (univ.filter (fun x => 0 < p.w x)) (by simp)
    (fun x => if f x = y then p.w x else 0)]
  apply sum_subset (filter_subset _ _)
  intro x _ hx
  have hz : p.w x = 0 :=
    le_antisymm (le_of_not_gt fun hp => hx (mem_filter.mpr ⟨mem_univ _, hp⟩)) (p.nonneg x)
  simp [hz]

/-- The marginal entropy of any finite simplex law equals R02 entropy on its positive support. -/
theorem entropy_on_support [DecidableEq Y] (p : Law X) (f : X → Y) :
    (p.push f).entropy = p.supportLaw.H (Setoid.ker (f ∘ Subtype.val)) := by
  rw [← p.push_supportLaw f]
  exact entropy_push_ofShannon _ _

private theorem entropy_snd_of_row [DecidableEq Z] (q : Law (Y × Z)) (y : Y)
    (hq : ∀ t z, t ≠ y → q.w (t, z) = 0) : (q.push Prod.snd).entropy = q.entropy := by
  have hpush (z : Z) : (q.push Prod.snd).w z = q.w (y, z) := by
    change (∑ u : Y × Z, if u.2 = z then q.w u else 0) = _
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ t, q.w (t, z) := by
        apply sum_congr rfl
        intro t _
        rw [sum_eq_single z]
        · simp
        · intro u _ hu
          simp [hu]
        · simp
      _ = _ := by
        rw [sum_eq_single y]
        · intro t _ ht
          exact hq t z ht
        · simp
  simp only [entropy, hpush, Fintype.sum_prod_type]
  symm
  rw [sum_eq_single y]
  · intro t _ ht
    simp [hq t _ ht]
  · simp

/-- Joint entropy of two finite readings is the first marginal entropy plus the
average entropy of the second reading on positive fibers of the first. -/
theorem finite_reading_chain [DecidableEq Y] [DecidableEq Z]
    (p : Law X) (f : X → Y) (g : X → Z) :
    (p.push (fun x => (f x, g x))).entropy =
      (p.push f).entropy + act f (fun q => (q.push g).entropy) p := by
  let k (x : X) := (f x, g x)
  have hpush : (p.push k).push Prod.fst = p.push f := push_comp p k Prod.fst
  rw [finite_chain (p.push k) Prod.fst, hpush]
  congr 1
  unfold act
  apply sum_congr rfl
  intro y _
  by_cases hy : 0 < (p.push f).w y
  · have hy' : 0 < ((p.push k).push Prod.fst).w y := hpush.symm ▸ hy
    rw [dif_pos hy', dif_pos hy, hpush]
    congr 1
    have hcond : (p.given f y hy).push k = (p.push k).given Prod.fst y hy' :=
      condition_push p k Prod.fst y hy
    let q := (p.push k).given Prod.fst y hy'
    calc
      q.entropy = (q.push Prod.snd).entropy := (entropy_snd_of_row q y
        (fun t z ht => off_fiber (p.push k) Prod.fst y hy' (x := (t, z)) ht)).symm
      _ = ((p.given f y hy).push g).entropy := by
        rw [show q = (p.given f y hy).push k from hcond.symm, push_comp]
        rfl
  · have hy' : ¬ 0 < ((p.push k).push Prod.fst).w y := hpush.symm ▸ hy
    rw [dif_neg hy', dif_neg hy]

end STE.Operational.R21.Law
