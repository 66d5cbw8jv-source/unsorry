import Unsorry.Putnam1967A5S4

open MeasureTheory Set
open scoped ENNReal

namespace Putnam1967A5

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def coords (p : Plane) : ℝ × ℝ := (p 0, p 1)

private def slice (K : Set Plane) (x : ℝ) : Set ℝ :=
  Prod.mk x ⁻¹' (coords '' K)

private lemma mem_slice {K : Set Plane} {x y : ℝ} :
    y ∈ slice K x ↔ ∃ p ∈ K, p 0 = x ∧ p 1 = y := by
  simp only [slice, mem_preimage, mem_image, coords, Prod.mk.injEq]

private lemma compact_slice {K : Set Plane} (hK : IsCompact K) (x : ℝ) :
    IsCompact (slice K x) := by
  have he : slice K x = (fun p : Plane => p 1) '' (K ∩ {p | p 0 = x}) := by
    ext y
    simp only [mem_slice, mem_image, mem_inter_iff, mem_setOf_eq, and_assoc]
  rw [he]
  exact (hK.inter_right (isClosed_eq (by fun_prop) continuous_const)).image (by fun_prop)

private lemma convex_slice {K : Set Plane} (hK : Convex ℝ K) (x : ℝ) :
    Convex ℝ (slice K x) := by
  intro y hy z hz a b ha hb hab
  obtain ⟨p, hp, px, py⟩ := mem_slice.mp hy
  obtain ⟨q, hq, qx, qz⟩ := mem_slice.mp hz
  refine mem_slice.mpr ⟨_, hK hp hq ha hb hab, ?_, ?_⟩
  · change a * p 0 + b * q 0 = x
    rw [px, qx, ← add_mul, hab, one_mul]
  · change a * p 1 + b * q 1 = a * y + b * z
    rw [py, qz]

private lemma area_by_slices {K : Set Plane} (hK : IsCompact K) :
    Measurable (fun x => volume (slice K x)) ∧
      volume K = ∫⁻ x, volume (slice K x) := by
  have hm := (hK.image (show Continuous coords from by unfold coords; fun_prop)).measurableSet
  refine ⟨measurable_measure_prodMk_left hm, ?_⟩
  have hp : MeasurePreserving coords volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have hinj : Function.Injective coords := by
    intro p q h
    obtain ⟨h₀, h₁⟩ := Prod.mk.inj h
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
  have he := hp.measure_preimage hm.nullMeasurableSet
  rw [preimage_image_eq _ hinj, Measure.volume_eq_prod, Measure.prod_apply hm] at he
  exact he

-- The extreme cross-differences span an interval of length equal to the
-- average of the two widths. Only the receiving slice must be convex.
private lemma paired_lengths {A B C : Set ℝ}
    (ha : IsCompact A) (hb : IsCompact B) (na : A.Nonempty) (nb : B.Nonempty)
    (hc : Convex ℝ C) (hd : ∀ a ∈ A, ∀ b ∈ B, (a - b) / 2 ∈ C) :
    volume A + volume B ≤ volume C + volume C := by
  have wa := csInf_le_csSup ha.bddBelow ha.bddAbove na
  have wb := csInf_le_csSup hb.bddBelow hb.bddAbove nb
  have hsub := hc.ordConnected.out
    (hd _ (ha.sInf_mem na) _ (hb.sSup_mem nb))
    (hd _ (ha.sSup_mem na) _ (hb.sInf_mem nb))
  have ha' : A ⊆ Icc (sInf A) (sSup A) :=
    fun _ h => ⟨csInf_le ha.bddBelow h, le_csSup ha.bddAbove h⟩
  have hb' : B ⊆ Icc (sInf B) (sSup B) :=
    fun _ h => ⟨csInf_le hb.bddBelow h, le_csSup hb.bddAbove h⟩
  refine (add_le_add (measure_mono ha') (measure_mono hb')).trans
    (le_trans ?_ (add_le_add (measure_mono hsub) (measure_mono hsub)))
  simp only [Real.volume_Icc]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr wa) (sub_nonneg.mpr wb)]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  linarith

private def disk : Set Plane := Metric.closedBall 0 (1 / 2)

-- Reflect in the midpoint of the horizontal projection. Since the projection
-- is an interval, the two slices are either both empty or both nonempty.
private lemma paired_slices {K : Set Plane} (hK : IsCompact K)
    (hc : Convex ℝ K) (hne : K.Nonempty) (hd : Metric.diam K ≤ 1) :
    ∃ c : ℝ, ∀ x : ℝ, volume (slice K (c + x)) + volume (slice K (c - x)) ≤
      volume (slice disk x) + volume (slice disk x) := by
  let S := (fun p : Plane => p 0) '' K
  have hx : Continuous (fun p : Plane => p 0) := by fun_prop
  have hproj : S = Icc (sInf S) (sSup S) :=
    eq_Icc_of_connected_compact ((hc.isConnected hne).image _ hx.continuousOn) (hK.image hx)
  have hne' (t : ℝ) : (slice K t).Nonempty ↔ t ∈ S := by
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨p, hp, ht, _⟩ := mem_slice.mp hy
      exact ⟨p, hp, ht⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p 1, mem_slice.mpr ⟨p, hp, rfl, rfl⟩⟩
  let c := (sInf S + sSup S) / 2
  refine ⟨c, fun x => ?_⟩
  have hpair : (slice K (c + x)).Nonempty ↔ (slice K (c - x)).Nonempty := by
    rw [hne', hne', hproj, mem_Icc, mem_Icc]
    unfold c
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  by_cases ha : (slice K (c + x)).Nonempty
  · refine paired_lengths (compact_slice hK _) (compact_slice hK _) ha (hpair.mp ha)
      (convex_slice (convex_closedBall _ _) x) ?_
    intro a ha' b hb'
    obtain ⟨p, hp, px, py⟩ := mem_slice.mp ha'
    obtain ⟨q, hq, qx, qy⟩ := mem_slice.mp hb'
    -- Half the difference of any two points lies in the disk.
    refine mem_slice.mpr ⟨(1 / 2 : ℝ) • (p - q), ?_, ?_, ?_⟩
    · have h := (Metric.dist_le_diam_of_mem hK.isBounded hp hq).trans hd
      rw [dist_eq_norm] at h
      rw [disk, Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    · change 1 / 2 * (p 0 - q 0) = x
      rw [px, qx]
      ring
    · change 1 / 2 * (p 1 - q 1) = (a - b) / 2
      rw [py, qy]
      ring
  · simp [not_nonempty_iff_eq_empty.mp ha, not_nonempty_iff_eq_empty.mp (mt hpair.mpr ha)]

private lemma area_le_disk {K : Set Plane} (hK : IsCompact K)
    (hc : Convex ℝ K) (hne : K.Nonempty) (hd : Metric.diam K ≤ 1) :
    volume K ≤ volume disk := by
  obtain ⟨c, h⟩ := paired_slices hK hc hne hd
  obtain ⟨hm, harea⟩ := area_by_slices hK
  obtain ⟨hm', harea'⟩ := area_by_slices (show IsCompact disk from isCompact_closedBall _ _)
  let f := fun t => volume (slice K t)
  have hsum : (∫⁻ x, f (c + x) + f (c - x)) ≤
      ∫⁻ x, volume (slice disk x) + volume (slice disk x) := lintegral_mono h
  have hm₁ : Measurable (fun x => f (c + x)) := hm.comp (measurable_const.add measurable_id)
  rw [lintegral_add_left hm₁, lintegral_add_left hm',
    lintegral_add_left_eq_self f c, lintegral_sub_left_eq_self f c] at hsum
  rw [harea, harea', ← ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num), two_mul, two_mul]
  exact hsum

end Putnam1967A5

open Putnam1967A5

/-- The planar isodiametric inequality for a set of diameter at most one. -/
theorem putnam_1967_a5_isodiametric_area_le (R : Set (EuclideanSpace ℝ (Fin 2)))
    (hd : ∀ P ∈ R, ∀ Q ∈ R, dist P Q ≤ 1) :
    (MeasureTheory.volume R).toReal ≤ Real.pi / 4 := by
  rw [← putnam_1967_a5_volume_closedBall_half_eq]
  apply ENNReal.toReal_mono (isCompact_closedBall _ _).measure_lt_top.ne
  rcases R.eq_empty_or_nonempty with rfl | hR
  · simp
  -- Taking the closed convex hull preserves diameter and avoids any
  -- measurability assumption on the original set.
  have hb : Bornology.IsBounded R := Metric.isBounded_iff.mpr ⟨1, hd⟩
  have hs : R ⊆ closure (convexHull ℝ R) := (subset_convexHull ℝ R).trans subset_closure
  refine (measure_mono hs).trans (area_le_disk
    (isBounded_convexHull.mpr hb).isCompact_closure (convex_convexHull ℝ R).closure
    (hR.mono hs) ?_)
  rw [Metric.diam_closure, convexHull_diam]
  exact Metric.diam_le_of_forall_dist_le zero_le_one hd
