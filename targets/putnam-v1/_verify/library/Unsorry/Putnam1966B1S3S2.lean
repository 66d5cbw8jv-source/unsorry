import Mathlib
import Unsorry.Putnam1966B1S3S1
import Unsorry.Putnam1966B1S4S2

open Set MeasureTheory

namespace Putnam1966B1

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private lemma span_three {a b c : Plane} (h : ¬ Collinear ℝ {a, b, c}) :
    affineSpan ℝ ({a, b, c} : Set Plane) = ⊤ := by
  have hi := affineIndependent_iff_not_collinear_set.mpr h
  have ht := hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simp [Plane, finrank_euclideanSpace])
  simpa only [Matrix.range_cons, Matrix.range_empty, Set.singleton_union, insert_empty_eq] using ht

variable {n : ℕ} (hn : n ≥ 3) (L : ZMod n → Plane)
  (hnoncol : ∀ i j k : ZMod n, i ≠ j ∧ j ≠ k ∧ k ≠ i → ¬ Collinear ℝ {L i, L j, L k})
  (hconvex : ∀ i : ZMod n, segment ℝ (L i) (L (i + 1)) ∩
    interior (convexHull ℝ {L j | j : ZMod n}) = ∅)

include hn in
private lemma consecutive_ne (i : ZMod n) : i ≠ i + 1 ∧ i + 1 + 1 ≠ i := by
  have nz (m : ℕ) (hm : m < n) (h : 0 < m) : (m : ZMod n) ≠ 0 := by
    intro he
    have := ZMod.val_natCast_of_lt hm
    rw [he, ZMod.val_zero] at this
    omega
  have h₁ : (1 : ZMod n) ≠ 0 := by simpa using nz 1 (by omega) (by decide)
  have h₂ : (1 : ZMod n) + 1 ≠ 0 := by
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using nz 2 (by omega) (by decide)
  exact ⟨fun h => h₁ (add_left_cancel (h.symm.trans (add_zero i).symm)),
    fun h => h₂ (add_left_cancel ((add_assoc i 1 1).symm.trans (h.trans (add_zero i).symm)))⟩

include hn hnoncol hconvex in
-- A supporting functional at the midpoint is maximized at both endpoints.
-- A third maximizing vertex would force it to be constant on the whole plane.
private lemma support (i : ZMod n) :
    ∃ f : StrongDual ℝ Plane, ∀ j : ZMod n, f (L j) ≤ f (L i) ∧
      (f (L j) = f (L i) ↔ j = i ∨ j = i + 1) := by
  let K := convexHull ℝ (range L)
  have hc : Convex ℝ K := convex_convexHull ℝ _
  have hspan := span_three (hnoncol i (i + 1) (i + 1 + 1)
    ⟨(consecutive_ne hn i).1, (consecutive_ne hn (i + 1)).1, (consecutive_ne hn i).2⟩)
  have hint : (interior K).Nonempty := by
    apply hc.interior_nonempty_iff_affineSpan_eq_top.mpr
    refine top_unique (hspan.ge.trans (affineSpan_mono ℝ ?_))
    exact (insert_subset (mem_range_self i)
      (insert_subset (mem_range_self (i + 1)) (singleton_subset_iff.mpr
        (mem_range_self (i + 1 + 1))))).trans (subset_convexHull ℝ _)
  let m := (1 / 2 : ℝ) • L i + (1 / 2 : ℝ) • L (i + 1)
  have hm : m ∉ interior K := by
    intro h
    have hseg : m ∈ segment ℝ (L i) (L (i + 1)) :=
      ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, rfl⟩
    exact Set.notMem_empty m (hconvex i ▸
      (show m ∈ segment ℝ (L i) (L (i + 1)) ∩ interior K from ⟨hseg, h⟩))
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hc.interior isOpen_interior hm
  have hle (j : ZMod n) : f (L j) ≤ f m := by
    have hcl : L j ∈ closure (interior K) := by
      rw [hc.closure_interior_eq_closure_of_nonempty_interior hint]
      exact subset_closure (subset_convexHull ℝ _ (mem_range_self j))
    exact closure_minimal (fun p hp => (hf p hp).le)
      (isClosed_le f.continuous continuous_const) hcl
  have avg : f m = 1/2 * f (L i) + 1/2 * f (L (i + 1)) := by
    simp only [m, map_add, map_smul, smul_eq_mul]
  have hi : f (L i) = f m := by linarith [hle i, hle (i + 1)]
  have hi' : f (L (i + 1)) = f m := by linarith
  refine ⟨f, fun j => ?_⟩
  rw [hi]
  refine ⟨hle j, ?_, ?_⟩
  · intro hj
    by_contra h
    push Not at h
    have ht := span_three (hnoncol i (i + 1) j ⟨(consecutive_ne hn i).1, h.2.symm, h.1⟩)
    have he : f.toLinearMap.toAffineMap = AffineMap.const ℝ Plane (f m) := by
      apply AffineMap.ext_on ht
      intro p hp
      rcases hp with rfl | rfl | hp
      · exact hi
      · exact hi'
      · rw [mem_singleton_iff.mp hp]
        exact hj
    obtain ⟨p, hp⟩ := hint
    exact (hf p hp).ne (DFunLike.congr_fun he p)
  · rintro (rfl | rfl)
    · exact hi
    · exact hi'

include hn in
private lemma separates (i j : ZMod n) (hij : i ≠ j) {f : StrongDual ℝ Plane}
    (hf : ∀ k : ZMod n, f (L k) ≤ f (L i) ∧ (f (L k) = f (L i) ↔ k = i ∨ k = i + 1))
    {p q : Plane} (hp : p ∈ openSegment ℝ (L i) (L (i + 1)))
    (hq : q ∈ openSegment ℝ (L j) (L (j + 1))) : f q < f p := by
  obtain ⟨u, v, _, _, huv, rfl⟩ := hp
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
  have hi := (hf (i + 1)).2.mpr (Or.inr rfl)
  have h₁ := (hf j).1
  have h₂ := (hf (j + 1)).1
  have hstrict : f (L j) < f (L i) ∨ f (L (j + 1)) < f (L i) := by
    by_cases h : j = i + 1
    · right
      apply lt_of_le_of_ne h₂
      rw [ne_eq, (hf (j + 1)).2, h]
      exact not_or_intro (consecutive_ne hn i).2 (consecutive_ne hn (i + 1)).1.symm
    · left
      exact lt_of_le_of_ne h₁ (fun e => h (((hf _).2.mp e).resolve_left hij.symm))
  simp only [map_add, map_smul, smul_eq_mul, hi, ← add_mul, huv, one_mul]
  calc
    _ < a * f (L i) + b * f (L i) := by
      rcases hstrict with h | h
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
          (mul_le_mul_of_nonneg_left h₂ hb.le)
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ ha.le)
          (mul_lt_mul_of_pos_left h hb)
    _ = f (L i) := by rw [← add_mul, hab, one_mul]

private lemma lift_coord (d : Fin 2) {p q : Plane} {x : ℝ}
    (hx : x ∈ uIoo (p d) (q d)) : ∃ z ∈ openSegment ℝ p q, z d = x := by
  have hne : p d ≠ q d := by
    intro h
    simp [h, uIoo] at hx
  have hs : x ∈ openSegment ℝ (p d) (q d) := by
    rw [openSegment_eq_Ioo' hne]
    exact hx
  obtain ⟨a, b, ha, hb, hab, he⟩ := hs
  exact ⟨a • p + b • q, ⟨a, b, ha, hb, hab, rfl⟩, he⟩

private lemma same_coord (d : Fin 2) {p q : Plane} (h : p d = q d) :
    ∃ t : ℝ, p - q = t • EuclideanSpace.single (1 - d) (1 : ℝ) := by
  refine ⟨p (1 - d) - q (1 - d), ?_⟩
  ext k
  fin_cases d <;> fin_cases k <;> norm_num [EuclideanSpace.single_apply]
  · exact sub_eq_zero.mpr h
  · rfl
  · rfl
  · exact sub_eq_zero.mpr h

private lemma sum_disjoint {ι : Type} (s : Finset ι) (x y : ι → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ i, x i ∈ Icc a b) (hy : ∀ i, y i ∈ Icc a b)
    (hd : (s : Set ι).PairwiseDisjoint (fun i => uIoo (x i) (y i))) :
    ∑ i ∈ s, |y i - x i| ≤ b - a := by
  let J := fun i => uIoo (x i) (y i)
  have hm (i : ι) : volume.real (J i) = |y i - x i| := by
    rw [measureReal_def, Real.volume_uIoo, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hs : (⋃ i ∈ s, J i) ⊆ Icc a b := by
    refine iUnion₂_subset fun i _ t ht => ?_
    exact ⟨(le_min (hx i).1 (hy i).1).trans ht.1.le,
      ht.2.le.trans (max_le (hx i).2 (hy i).2)⟩
  calc
    _ = ∑ i ∈ s, volume.real (J i) := Finset.sum_congr rfl fun i _ => (hm i).symm
    _ = volume.real (⋃ i ∈ s, J i) :=
      (measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioo)
        (fun _ _ => by rw [Real.volume_uIoo]; exact ENNReal.ofReal_ne_top)).symm
    _ ≤ volume.real (Icc a b) := measureReal_mono hs isCompact_Icc.measure_lt_top.ne
    _ = b - a := Real.volume_real_Icc_of_le hab

include hn hnoncol hconvex in
/-- For either coordinate the total variation along the boundary is at most twice
the width. Group the edges by the side of the supporting line facing outwards.
Within each group the open projected intervals are pairwise disjoint. -/
lemma variation_le (d : Fin 2) (a b : ℝ) (bounds : ∀ i, L i d ∈ Icc a b) :
    ∑ i : Fin n, |L (i + 1) d - L i d| ≤ 2 * (b - a) := by
  classical
  choose f hf using support hn L hnoncol hconvex
  let v := EuclideanSpace.single (1 - d) (1 : ℝ)
  let pos := fun i : Fin n => 0 ≤ f i v
  let x := fun i : Fin n => L i d
  let y := fun i : Fin n => L (i + 1) d
  have inj : Function.Injective (fun i : Fin n => (i.val : ZMod n)) := by
    intro i j h
    apply Fin.ext
    have he := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] using he
  have disj (i j : Fin n) (hne : i ≠ j) (hs : pos i ↔ pos j) :
      Disjoint (uIoo (x i) (y i)) (uIoo (x j) (y j)) := by
    apply Set.disjoint_left.mpr
    intro r hi hj
    obtain ⟨p, hp, he⟩ := lift_coord d (p := L i) (q := L (i + 1)) hi
    obtain ⟨q, hq, he'⟩ := lift_coord d (p := L j) (q := L (j + 1)) hj
    obtain ⟨t, ht⟩ := same_coord d (he.trans he'.symm)
    have h₁ : 0 < f i (p - q) := by
      rw [map_sub]
      exact sub_pos.mpr (separates hn L _ _ (inj.ne hne) (hf i) hp hq)
    have h₂ : f j (p - q) < 0 := by
      rw [map_sub]
      exact sub_neg.mpr (separates hn L _ _ (inj.ne hne.symm) (hf j) hq hp)
    rw [ht, map_smul, smul_eq_mul] at h₁ h₂
    rcases mul_pos_iff.mp h₁ with ⟨hpos, hi⟩ | ⟨hneg, hi⟩
    · exact h₂.not_ge (mul_nonneg hpos.le (hs.mp hi.le))
    · have hj : f j v ≤ 0 := le_of_not_ge (mt hs.mpr (not_le.mpr hi))
      exact h₂.not_ge (mul_nonneg_of_nonpos_of_nonpos hneg.le hj)
  have group (s : Finset (Fin n)) (hs : ∀ i ∈ s, ∀ j ∈ s, pos i ↔ pos j) :
      ∑ i ∈ s, |y i - x i| ≤ b - a := by
    apply sum_disjoint s x y ((bounds 0).1.trans (bounds 0).2)
      (fun _ => bounds _) (fun _ => bounds _)
    exact fun i hi j hj hij => disj i j hij (hs i hi j hj)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ pos, two_mul]
  exact add_le_add (group _ fun _ hi _ hj =>
    iff_of_true (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    (group _ fun _ hi _ hj =>
      iff_of_false (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)

end Putnam1966B1

open Putnam1966B1

/-- The rightward travel around a convex polygon in the unit square is at most one. -/
theorem putnam_1966_b1_proj_x_pos_variation_le_one (n : ℕ) (hn : n ≥ 3)
    (L : ZMod n → (EuclideanSpace ℝ (Fin 2)))
    (hsq : ∀ i : ZMod n, L i 0 ∈ Set.Icc 0 1 ∧ L i 1 ∈ Set.Icc 0 1)
    (hnoncol : ∀ i j k : ZMod n, i ≠ j ∧ j ≠ k ∧ k ≠ i → ¬Collinear ℝ {L i, L j, L k})
    (hconvex : ∀ i : ZMod n, segment ℝ (L i) (L (i + 1)) ∩
      interior (convexHull ℝ {L j | j : ZMod n}) = ∅) :
    ∑ i : Fin n, max (L (i + 1) 0 - L i 0) 0 ≤ 1 := by
  have h := variation_le hn L hnoncol hconvex 0 0 1 (fun i => (hsq i).1)
  rw [putnam_1966_b1_proj_y_abs_split n (fun i => L (i + 1) 0 - L i 0),
    putnam_1966_b1_proj_x_signed_telescope n hn L] at h
  linarith
