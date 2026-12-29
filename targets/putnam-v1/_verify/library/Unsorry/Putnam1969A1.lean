import Mathlib

open Matrix Filter Topology Set Nat
abbrev putnam_1969_a1_solution : Set (Set ℝ) := {{x} | x : ℝ} ∪ {Set.Ici x | x : ℝ} ∪ {Set.Iic x | x : ℝ} ∪ {Set.Iio x | x : ℝ} ∪ {Set.Ioi x | x : ℝ} ∪ {Set.univ}

namespace Putnam1969A1

private abbrev Point := Fin 2 → ℝ
private abbrev Poly := MvPolynomial (Fin 2) ℝ

-- The restriction of f to the line through the origin and x is a univariate polynomial.
private lemma on_line (f : Poly) (x : Point) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ, p.eval t = MvPolynomial.eval (fun i => t * x i) f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, fun t => by simp⟩
  | add f g hf hg =>
    obtain ⟨p, hp⟩ := hf
    obtain ⟨q, hq⟩ := hg
    exact ⟨p + q, fun t => by simp [hp, hq]⟩
  | mul_X f i hf =>
    obtain ⟨p, hp⟩ := hf
    refine ⟨p * (Polynomial.X * Polynomial.C (x i)), fun t => ?_⟩
    rw [Polynomial.eval_mul, hp, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, map_mul, MvPolynomial.eval_X]

private lemma bounded_range (f : Poly) {a b : ℝ}
    (h : range (fun x => MvPolynomial.eval x f) ⊆ Icc a b) :
    range (fun x => MvPolynomial.eval x f) = {MvPolynomial.eval 0 f} := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr fun x => ?_)
    (singleton_subset_iff.mpr (mem_range_self 0))
  obtain ⟨p, hp⟩ := on_line f x
  have hdeg : p.degree ≤ 0 := by
    apply p.abs_isBoundedUnder_iff.mp
    refine ⟨max (-a) b, eventually_map.mpr (Eventually.of_forall fun t => ?_)⟩
    rw [hp]
    obtain ⟨hl, hu⟩ := h (mem_range_self (fun i => t * x i))
    exact abs_le.mpr ⟨(neg_le.mpr (le_max_left (-a) b)).trans hl, hu.trans (le_max_right _ _)⟩
  have he : p.eval 1 = p.eval 0 := by
    rw [Polynomial.eq_C_of_degree_le_zero hdeg, Polynomial.eval_C, Polynomial.eval_C]
  rw [hp, hp] at he
  simpa [Pi.zero_def] using he

private lemma classify (f : Poly) :
    range (fun x => MvPolynomial.eval x f) ∈ putnam_1969_a1_solution := by
  let S := range (fun x => MvPolynomial.eval x f)
  have hc : IsPreconnected S := isPreconnected_range (MvPolynomial.continuous_eval f)
  have h := hc.mem_intervals
  change S ∈ putnam_1969_a1_solution
  have hb (hs : S ⊆ Icc (sInf S) (sSup S)) : S ∈ putnam_1969_a1_solution := by
    rw [show S = {MvPolynomial.eval 0 f} from bounded_range f hs]
    exact .inl (.inl (.inl (.inl (.inl ⟨_, rfl⟩))))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact hb h.subset
  · exact hb (h.subset.trans Ico_subset_Icc_self)
  · exact hb (h.subset.trans Ioc_subset_Icc_self)
  · exact hb (h.subset.trans Ioo_subset_Icc_self)
  · exact .inl (.inl (.inl (.inl (.inr ⟨_, h.symm⟩))))
  · exact .inl (.inr ⟨_, h.symm⟩)
  · exact .inl (.inl (.inl (.inr ⟨_, h.symm⟩)))
  · exact .inl (.inl (.inr ⟨_, h.symm⟩))
  · exact .inr h
  · exact (Set.range_nonempty _).ne_empty h |>.elim

private lemma squares (r : ℝ) : (∃ x : Point, x 0 ^ 2 = r) ↔ 0 ≤ r := by
  constructor
  · rintro ⟨x, rfl⟩
    exact sq_nonneg _
  · exact fun hr => ⟨fun _ => Real.sqrt r, Real.sq_sqrt hr⟩

-- This sum of squares never vanishes but has no strictly positive lower bound.
private lemma positive_values (r : ℝ) :
    (∃ x : Point, (x 0 * x 1 - 1) ^ 2 + x 0 ^ 2 = r) ↔ 0 < r := by
  constructor
  · rintro ⟨x, rfl⟩
    by_cases hx : x 0 = 0
    · norm_num [hx]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hx)
  · intro hr
    refine ⟨![Real.sqrt r, (Real.sqrt r)⁻¹], ?_⟩
    simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne', Real.sq_sqrt hr.le]

private lemma right_ray (a z t : ℝ) : a + t = z ↔ t = z - a := by
  rw [eq_sub_iff_add_eq, add_comm t]

private lemma left_ray (a z t : ℝ) : a - t = z ↔ t = a - z := by
  rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add, add_comm t, eq_comm]

end Putnam1969A1

open Putnam1969A1 MvPolynomial

theorem putnam_1969_a1 : {{z : ℝ | ∃ x : Fin 2 → ℝ, MvPolynomial.eval x f = z} | f : MvPolynomial (Fin 2) ℝ} = putnam_1969_a1_solution := by
  apply Set.Subset.antisymm
  · rintro _ ⟨f, rfl⟩
    exact classify f
  · intro S hS
    simp only [putnam_1969_a1_solution, mem_union, mem_setOf_eq, mem_singleton_iff] at hS
    rcases hS with ((((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩) | rfl
    · refine ⟨C a, ?_⟩
      ext z
      simp [eq_comm]
    · refine ⟨C a + X 0 ^ 2, ?_⟩
      ext z
      simp only [mem_setOf_eq, mem_Ici, map_add, eval_C, map_pow, eval_X, right_ray a z,
        squares, sub_nonneg]
    · refine ⟨C a - X 0 ^ 2, ?_⟩
      ext z
      simp only [mem_setOf_eq, mem_Iic, map_sub, eval_C, map_pow, eval_X,
        left_ray a z, squares, sub_nonneg]
    · refine ⟨C a - ((X 0 * X 1 - 1) ^ 2 + X 0 ^ 2), ?_⟩
      ext z
      simp only [mem_setOf_eq, mem_Iio, map_sub, eval_C, map_pow, eval_X, map_add, map_mul,
        map_one, left_ray a z, positive_values, sub_pos]
    · refine ⟨C a + ((X 0 * X 1 - 1) ^ 2 + X 0 ^ 2), ?_⟩
      ext z
      simp only [mem_setOf_eq, mem_Ioi, map_sub, eval_C, map_pow, eval_X, map_add, map_mul,
        map_one, right_ray a z, positive_values, sub_pos]
    · refine ⟨X 0, Set.eq_univ_of_forall fun z => ?_⟩
      exact ⟨fun _ => z, by simp⟩
