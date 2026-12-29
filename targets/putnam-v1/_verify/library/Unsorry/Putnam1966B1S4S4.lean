import Mathlib
import Unsorry.Putnam1966B1S3S2
import Unsorry.Putnam1966B1S4S1
import Unsorry.Putnam1966B1S4S2

/-- Choose a highest and a lowest vertex. Their vertical separation bounds
the total upward travel because the signed vertical displacements sum to zero. -/
theorem putnam_1966_b1_proj_y_upvar_le_vertex_diff (n : ℕ) (hn : n ≥ 3)
    (L : ZMod n → EuclideanSpace ℝ (Fin 2))
    (hsq : ∀ i : ZMod n, L i 0 ∈ Set.Icc 0 1 ∧ L i 1 ∈ Set.Icc 0 1)
    (hnoncol : ∀ i j k : ZMod n, i ≠ j ∧ j ≠ k ∧ k ≠ i → ¬Collinear ℝ {L i, L j, L k})
    (hconvex : ∀ i : ZMod n, segment ℝ (L i) (L (i + 1)) ∩
      interior (convexHull ℝ {L j | j : ZMod n}) = ∅) :
    ∃ a b : ZMod n, ∑ i : Fin n, max (L (i + 1) 1 - L i 1) 0 ≤ L a 1 - L b 1 := by
  haveI : NeZero n := ⟨by omega⟩
  let Y := Set.range (fun i => L i 1)
  have hY : Y ⊆ Set.Icc (0 : ℝ) 1 := Set.range_subset_iff.mpr fun i => (hsq i).2
  have hne : Y.Nonempty := Set.range_nonempty _
  have hfin : Y.Finite := Set.finite_range _
  obtain ⟨a, ha⟩ := hne.csSup_mem hfin
  obtain ⟨b, hb⟩ := hne.csInf_mem hfin
  refine ⟨a, b, ?_⟩
  have h := Putnam1966B1.variation_le hn L hnoncol hconvex 1 (sInf Y) (sSup Y)
    (fun i => ⟨csInf_le ⟨0, fun _ hy => (hY hy).1⟩ (Set.mem_range_self i),
      le_csSup ⟨1, fun _ hy => (hY hy).2⟩ (Set.mem_range_self i)⟩)
  change L a 1 = sSup Y at ha
  change L b 1 = sInf Y at hb
  rw [ha, hb]
  rw [putnam_1966_b1_proj_y_abs_split n (fun i => L (i + 1) 1 - L i 1),
    putnam_1966_b1_proj_y_telescope n L] at h
  linarith
