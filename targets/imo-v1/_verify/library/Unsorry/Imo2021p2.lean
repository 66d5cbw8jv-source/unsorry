import Mathlib

open Set MeasureTheory

namespace Imo2021P2

private noncomputable def cut (a c t : ℝ) := √(min t a) - c * min t a

-- On a gap (b, a) between successive sample values, replace the square root
-- by its secant line. Both sides agree at every sample, including the endpoints.
private lemma cut_step {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hba : b ≤ a)
    (c t : ℝ) (ht : t ≤ b ∨ a ≤ t) :
    cut a c t = cut b (1 / (√a + √b)) t + (1 / (√a + √b) - c) * min t a := by
  rcases ht with ht | ht
  · simp only [cut, min_eq_left ht, min_eq_left (ht.trans hba)]
    ring
  · have h : √a - √b = 1 / (√a + √b) * (a - b) := by
      rw [div_mul_eq_mul_div, eq_div_iff (by positivity : √a + √b ≠ 0)]
      nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb]
    simp only [cut, min_eq_right ht, min_eq_right (hba.trans ht)]
    linarith

-- A comparison at all truncation levels passes to the square root. Work down
-- the finite list of sample values, accumulating nonnegative changes of slope.
private lemma sqrt_sum_le {ι : Type} [Fintype ι] (u v : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ r : ℝ, 0 ≤ r → ∑ i, min (u i) r ≤ ∑ i, min (v i) r) :
    ∑ i, √(u i) ≤ ∑ i, √(v i) := by
  classical
  let S := insert (0 : ℝ) ((Finset.univ.image u) ∪ (Finset.univ.image v))
  have hz : 0 ∈ S := Finset.mem_insert_self _ _
  have huS (i : ι) : u i ∈ S := by
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem u
      (Finset.mem_univ i)))
  have hvS (i : ι) : v i ∈ S := by
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem v
      (Finset.mem_univ i)))
  have aux (s : Finset ℝ) (hs : 0 ∈ s) (a : ℝ) (ha : a ∈ s) (hmax : ∀ t ∈ s, t ≤ a)
      (hsamp : ∀ t ∈ S, t < a → t ∈ s) (c : ℝ) (hc : 0 ≤ c) (hsl : c * (2 * √a) ≤ 1) :
      ∑ i, cut a c (u i) ≤ ∑ i, cut a c (v i) := by
    induction s using Finset.strongInductionOn generalizing a c with
    | _ s ih =>
      rcases (hmax 0 hs).eq_or_lt with ha0 | ha0
      · subst a
        simp [cut, min_eq_right (hu _), min_eq_right (hv _)]
      have hzero : 0 ∈ s.erase a := Finset.mem_erase.mpr ⟨ha0.ne, hs⟩
      let b := (s.erase a).max' ⟨0, hzero⟩
      have hb : b ∈ s.erase a := Finset.max'_mem _ _
      have hb0 : 0 ≤ b := Finset.le_max' _ _ hzero
      have hba : b ≤ a := hmax b (Finset.mem_of_mem_erase hb)
      have hgap (t : ℝ) (ht : t ∈ S) (hta : t < a) : t ∈ s.erase a :=
        Finset.mem_erase.mpr ⟨hta.ne, hsamp t ht hta⟩
      let d := 1 / (√a + √b)
      have hp : 0 < √a + √b := by positivity
      have hroot := Real.sqrt_le_sqrt hba
      have hcd : c ≤ d := (le_div_iff₀ hp).mpr
        ((mul_le_mul_of_nonneg_left (by linarith : √a + √b ≤ 2 * √a) hc).trans hsl)
      have hd : d * (2 * √b) ≤ 1 := by
        rw [show d = 1 / (√a + √b) from rfl, div_mul_eq_mul_div, div_le_iff₀ hp]
        linarith
      have hind := ih (s.erase a) (Finset.erase_ssubset ha) hzero b hb
        (fun t ht => Finset.le_max' _ t ht) (fun t ht htb => hgap t ht (htb.trans_le hba))
        d (by unfold d; positivity) hd
      have step (t : ℝ) (ht : t ∈ S) :
          cut a c t = cut b d t + (d - c) * min t a := by
        apply cut_step ha0 hb0 hba
        exact or_iff_not_imp_right.mpr fun hn => Finset.le_max' _ t (hgap t ht (lt_of_not_ge hn))
      simp_rw [show ∀ i, cut a c (u i) = _ from fun i => step _ (huS i),
        show ∀ i, cut a c (v i) = _ from fun i => step _ (hvS i)]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_le_add hind (mul_le_mul_of_nonneg_left (h a ha0.le) (sub_nonneg.mpr hcd))
  let a := S.max' ⟨0, hz⟩
  have hh := aux S hz a (Finset.max'_mem _ _) (fun t ht => Finset.le_max' _ t ht)
    (fun _ ht _ => ht) 0 le_rfl (by simp)
  have h₁ (i : ι) : u i ≤ a := Finset.le_max' _ _ (huS i)
  have h₂ (i : ι) : v i ≤ a := Finset.le_max' _ _ (hvS i)
  simpa [cut, min_eq_left (h₁ _), min_eq_left (h₂ _)] using hh

private lemma overlap (a b r : ℝ) :
    volume.real (Icc a (a + r) ∩ Icc b (b + r)) = r - min |a - b| r := by
  rw [Icc_inter_Icc, Real.volume_real_Icc]
  have hd : min (a + r) (b + r) - max a b = r - |a - b| := by
    rcases le_total a b with h | h
    · rw [min_eq_left (add_le_add h (le_refl r)), max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right (add_le_add h (le_refl r)), max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [hd]
  rcases le_total |a - b| r with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_left h]
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_right h, sub_self]

variable {n : ℕ}

private noncomputable def cover (x : Fin n → ℝ) (r t : ℝ) :=
  ∑ i, (Icc (x i) (x i + r)).indicator (1 : ℝ → ℝ) t

-- The integral of two coverage counts multiplied together adds the lengths
-- of the pairwise intersections, i.e. the deficits from the truncation level.
private lemma cover_mul (x y : Fin n → ℝ) (r : ℝ) :
    Integrable (fun t => cover x r t * cover y r t) ∧
    (∫ t, cover x r t * cover y r t) =
      ∑ k : Fin n × Fin n, (r - min |x k.1 - y k.2| r) := by
  let I (k : Fin n × Fin n) := Icc (x k.1) (x k.1 + r) ∩ Icc (y k.2) (y k.2 + r)
  have hm (k) : MeasurableSet (I k) := measurableSet_Icc.inter measurableSet_Icc
  have hint (k) : Integrable ((I k).indicator (1 : ℝ → ℝ)) := by
    apply (integrable_indicator_iff (hm k)).mpr
    exact integrableOn_const (isCompact_Icc.inter isCompact_Icc).measure_lt_top.ne
  have he : (fun t => cover x r t * cover y r t) =
      fun t => ∑ k : Fin n × Fin n, (I k).indicator (1 : ℝ → ℝ) t := by
    funext t
    rw [cover, cover, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [I, Set.indicator, Set.mem_inter_iff, Pi.one_apply]
    split_ifs <;> simp_all
  rw [he]
  refine ⟨integrable_finsetSum _ fun k _ => hint k, ?_⟩
  rw [integral_finsetSum _ (fun k _ => hint k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_indicator_one (hm k)]
  exact overlap _ _ _

private lemma truncated (x : Fin n → ℝ) (r : ℝ) :
    ∑ k : Fin n × Fin n, min |x k.1 - x k.2| r ≤
      ∑ k : Fin n × Fin n, min |x k.1 + x k.2| r := by
  obtain ⟨h₁, e₁⟩ := cover_mul x x r
  obtain ⟨h₂, e₂⟩ := cover_mul (-x) (-x) r
  obtain ⟨h₃, e₃⟩ := cover_mul x (-x) r
  have h : (∫ t, 2 * (cover x r t * cover (-x) r t)) ≤
      ∫ t, cover x r t * cover x r t + cover (-x) r t * cover (-x) r t := by
    apply integral_mono (h₃.const_mul 2) (h₁.add h₂)
    intro t
    change 2 * (cover x r t * cover (-x) r t) ≤
      cover x r t * cover x r t + cover (-x) r t * cover (-x) r t
    nlinarith [sq_nonneg (cover x r t - cover (-x) r t)]
  rw [integral_const_mul, integral_add h₁ h₂, e₁, e₂, e₃] at h
  have hreflect (a b : ℝ) : |-a + b| = |a - b| := by
    rw [neg_add_eq_sub, abs_sub_comm]
  simp only [Pi.neg_apply, sub_neg_eq_add, hreflect, Finset.sum_sub_distrib] at h
  linarith

end Imo2021P2

open Imo2021P2

theorem imo2021p2 {n : ℕ} (x : Fin n → ℝ) :
    ∑ i, ∑ j, √|x i - x j| ≤ ∑ i, ∑ j, √|x i + x j| := by
  have h := sqrt_sum_le (fun k : Fin n × Fin n => |x k.1 - x k.2|)
    (fun k => |x k.1 + x k.2|) (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    (fun r _ => truncated x r)
  rwa [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
