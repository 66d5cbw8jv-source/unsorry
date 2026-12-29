import Mathlib

open Metric Set EuclideanGeometry Filter FormalMultilinearSeries
open scoped Topology

namespace Putnam1970A1

-- A nonzero value of the totalized sum guarantees actual summability.
private lemma series_at_zero (f : ℝ → ℝ) (p : ℕ → ℝ) (hf : ContinuousAt f 0)
    (hne : f 0 ≠ 0) (hp : ∀ᶠ x in 𝓝 (0 : ℝ), ∑' n, p n * x ^ n = f x) :
    HasFPowerSeriesAt f (ofScalars ℝ p) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [hp, hf.eventually_ne hne] with x hx hn
  have hs : Summable (fun n => p n * x ^ n) := by
    by_contra h
    exact hn (hx.symm.trans (tsum_eq_zero_of_not_summable h))
  simp only [coeff_ofScalars, smul_eq_mul, zero_add, mul_comm (x ^ _), ← hx]
  exact hs.hasSum

private lemma exp_cos_series (a b : ℝ) (z : ℂ) (hz : z = a + b * Complex.I) :
    HasFPowerSeriesAt (fun x : ℝ => Real.exp (a*x) * Real.cos (b*x))
      (ofScalars ℝ fun n => (z ^ n).re / n.factorial) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards with x
  have h := Complex.hasSum_re (NormedSpace.expSeries_div_hasSum_exp (z * (x : ℂ)))
  rw [← Complex.exp_eq_exp_ℂ, Complex.exp_re] at h
  have hr : (z * (x : ℂ)).re = a * x := by simp [hz]
  have hi : (z * (x : ℂ)).im = b * x := by simp [hz]
  rw [hr, hi] at h
  simp only [coeff_ofScalars, smul_eq_mul, zero_add]
  refine h.congr_fun fun n => ?_
  rw [mul_pow, Complex.div_natCast_re, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

end Putnam1970A1

open Putnam1970A1

theorem putnam_1970_a1 (a b : ℝ)
(ha : a > 0)
(hb : b > 0)
(f : ℝ → ℝ)
(f_def : f = fun x : ℝ => Real.exp (a*x) * Real.cos (b*x))
(p : ℕ → ℝ)
(hp : ∃ c : ℝ, c > 0 ∧ ∀ x ∈ ball 0 c, ∑' n : ℕ, (p n)*x^n = f x)
(S : Set ℕ)
(S_def : S = {n : ℕ | p n = 0})
: S = ∅ ∨ ¬Finite S := by
  obtain ⟨c, hc, h⟩ := hp
  subst f S
  let z : ℂ := a + b * Complex.I
  have hseries := series_at_zero (fun x : ℝ => Real.exp (a*x) * Real.cos (b*x)) p
    (by fun_prop) (by simp) (eventually_of_mem (ball_mem_nhds (0 : ℝ) hc) h)
  have heq : p = fun n => (z ^ n).re / n.factorial :=
    ofScalars_series_injective ℝ ℝ
      (hseries.eq_formalMultilinearSeries (exp_cos_series a b z rfl))
  have hz (n : ℕ) : p n = 0 ↔ (z ^ n).re = 0 := by
    rw [heq]
    simp [div_eq_zero_iff, Nat.factorial_ne_zero]
  -- The cube of a purely imaginary number is purely imaginary again.
  refine or_iff_not_imp_left.mpr fun hne hf => ?_
  obtain ⟨n, hn, hmax⟩ := Set.Finite.exists_maximal hf (Set.nonempty_iff_ne_empty.mpr hne)
  have him := (hz n).mp hn
  have hz0 : z ≠ 0 := by
    have hsum : 0 < z.re + z.im := by simpa [z] using add_pos ha hb
    intro e
    simp [e] at hsum
  have hnonreal : (z ^ n).im ≠ 0 := fun hi => pow_ne_zero n hz0 (Complex.ext him hi)
  have hpos : n ≠ 0 := by
    rintro rfl
    simp at hnonreal
  have hnext : n * 3 ∈ {i | p i = 0} := by
    apply (hz _).mpr
    rw [pow_mul, pow_succ (z ^ n) 2, pow_two]
    simp [Complex.mul_re, Complex.mul_im, him]
  have := hmax hnext (show n ≤ n * 3 by omega)
  change n * 3 ≤ n at this
  omega
