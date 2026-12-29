import Mathlib

open Set Function Filter Topology
open scoped RealInnerProductSpace

namespace Putnam1964B6

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- Rotate by a quarter turn and normalize.
private lemma perpendicular {v : Plane} (hv : v ≠ 0) :
    ∃ u : Plane, ‖u‖ = 1 ∧ ⟪u, v⟫ = 0 := by
  let w : Plane := !₂[-v 1, v 0]
  have hw : w ≠ 0 := by
    intro e
    have h₀ := congrArg (fun x : Plane => x 0) e
    have h₁ := congrArg (fun x : Plane => x 1) e
    apply hv
    ext i
    fin_cases i <;> simp_all [w]
  have h : ⟪w, v⟫ = 0 := by
    simp [w, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  · rw [real_inner_smul_left, h, mul_zero]

-- There is only one point within distance one of both endpoints of a diameter.
private lemma center {x y c : Plane} (h : dist x y = 2)
    (hx : dist c x ≤ 1) (hy : dist c y ≤ 1) : c = midpoint ℝ x y := by
  have t := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
    c x y
  rw [h] at t
  apply dist_eq_zero.mp
  nlinarith [dist_nonneg (x := c) (y := x), dist_nonneg (x := c) (y := y),
    dist_nonneg (x := c) (y := midpoint ℝ x y)]

end Putnam1964B6

open Putnam1964B6

theorem putnam_1964_b6 (D : Set (EuclideanSpace ℝ (Fin 2)))
    (hD : D = {v : EuclideanSpace ℝ (Fin 2) | dist 0 v ≤ 1})
    (cong : Set (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)) → Prop)
    (hcong : ∀ A B, cong A B ↔ ∃ f : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)), B = f '' A ∧ ∀ v w : EuclideanSpace ℝ (Fin 2), dist v w = dist (f v) (f w))
    : (¬∃ A B : Set (EuclideanSpace ℝ (Fin 2)), cong A B ∧ A ∩ B = ∅ ∧ A ∪ B = D) := by
  rintro ⟨A, B, hc, hab, hu⟩
  obtain ⟨f, rfl, hf⟩ := (hcong A B).mp hc
  have mem (x) : x ∈ A ∨ x ∈ f '' A ↔ dist 0 x ≤ 1 := by
    rw [← Set.mem_union, hu, hD]
    rfl
  have hv : f 0 ≠ 0 := by
    intro he
    have hzero : (0 : Plane) ∈ A := by
      rcases (mem 0).mpr (by simp) with h | ⟨x, hx, hx0⟩
      · exact h
      · have e : x = 0 := dist_eq_zero.mp (by rw [hf x 0, hx0, he, dist_self])
        exact e ▸ hx
    have hboth : (0 : Plane) ∈ A ∩ f '' A := ⟨hzero, 0, hzero, he⟩
    rw [hab] at hboth
    exact hboth
  -- The image of A lies in the unit disk about f 0. Two opposite points
  -- of the original circle are outside that disk, so both must lie in A.
  have image (p : Plane) (hp : ‖p‖ = 1) (ho : ⟪p, f 0⟫ = 0) : dist 0 (f p) ≤ 1 := by
    have hA : p ∈ A := by
      apply ((mem p).mpr (by simp [hp])).resolve_right
      rintro ⟨q, hq, rfl⟩
      have hq' := (mem q).mp (Or.inl hq)
      rw [hf 0 q, dist_comm, dist_eq_norm] at hq'
      have hsq := norm_sub_sq_eq_norm_sq_add_norm_sq_real ho
      rw [hp] at hsq
      nlinarith [norm_pos_iff.mpr hv, norm_nonneg (f q - f 0)]
    exact (mem (f p)).mp (Or.inr ⟨p, hA, rfl⟩)
  obtain ⟨u, hu₁, hu₀⟩ := perpendicular hv
  have hd : dist (f u) (f (-u)) = 2 := by
    rw [← hf, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hu₁]
    norm_num
  have hc₀ := center hd (image u hu₁ hu₀)
    (image (-u) (by simp [hu₁]) (by simp [hu₀]))
  have hcf : f 0 = midpoint ℝ (f u) (f (-u)) :=
    center hd (by rw [← hf]; simp [hu₁]) (by rw [← hf]; simp [hu₁])
  exact hv (hcf.trans hc₀.symm)
