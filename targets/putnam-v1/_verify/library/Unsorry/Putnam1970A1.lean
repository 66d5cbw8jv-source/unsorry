import Mathlib

open Metric Set EuclideanGeometry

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
  -- The coefficient argument works for arbitrary real parameters.
  have _ := ha
  have _ := hb
  obtain ⟨c, hc, hp⟩ := hp
  let z : ℂ := ⟨a, b⟩
  let q : ℕ → ℝ := fun n => (z ^ n).re / n.factorial
  -- Take real parts of the exponential series for exp (z * x).
  have hq (x : ℝ) : ∑' n, q n * x ^ n = f x := by
    have he := NormedSpace.expSeries_div_hasSum_exp (z * (x : ℂ))
    rw [← Complex.exp_eq_exp_ℂ] at he
    rw [← show (Complex.exp (z * (x : ℂ))).re = f x by
      simp [Complex.exp_re, Complex.mul_re, Complex.mul_im, z, f_def]]
    refine Eq.trans (tsum_congr fun n => ?_) (Complex.hasSum_re he).tsum_eq
    simp only [q, mul_pow, Complex.div_natCast_re, ← Complex.ofReal_pow,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  -- A nonzero sum at one nonzero point forces a positive convergence radius.
  have hf : ContinuousAt f 0 := by rw [f_def]; fun_prop
  have hf0 : f 0 ≠ 0 := by simp [f_def]
  have hev := (Filter.eventually_mem_set.mpr (Metric.ball_mem_nhds (0 : ℝ) hc)).and
    (hf.eventually_ne hf0)
  obtain ⟨t, ⟨ht, hft⟩, ht0⟩ :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
      self_mem_nhdsWithin).exists
  change t ≠ 0 at ht0
  have series (u : ℕ → ℝ) (hu : ∀ x ∈ ball 0 c, ∑' n, u n * x ^ n = f x) :
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ u) 0 := by
    have hs : Summable (fun n => u n * t ^ n) := by
      by_contra hn
      exact hft ((hu t ht).symm.trans (tsum_eq_zero_of_not_summable hn))
    let P := FormalMultilinearSeries.ofScalars ℝ u
    have hr : 0 < P.radius := by
      refine lt_of_lt_of_le (ENNReal.coe_pos.mpr (nnnorm_pos.mpr ht0))
        (P.le_radius_of_tendsto (l := 0) ?_)
      simpa only [P, FormalMultilinearSeries.ofScalars_norm, coe_nnnorm,
        norm_mul, norm_pow, norm_zero] using hs.tendsto_atTop_zero.norm
    apply (P.hasFPowerSeriesOnBall hr).hasFPowerSeriesAt.congr
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with x hx
    change FormalMultilinearSeries.ofScalarsSum u x = f x
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    exact hu x hx
  have heq := (series p hp).eq_formalMultilinearSeries (series q fun x _ => hq x)
  have hz (n : ℕ) : n ∈ S ↔ (z ^ n).re = 0 := by
    have hn := congrArg (fun P : FormalMultilinearSeries ℝ ℝ ℝ => P.coeff n) heq
    simp only [FormalMultilinearSeries.coeff_ofScalars] at hn
    simp [S_def, hn, q, div_eq_zero_iff, Nat.factorial_ne_zero]
  -- A purely imaginary power stays purely imaginary when cubed.
  by_cases h : S = ∅
  · exact Or.inl h
  right
  intro hfin
  obtain ⟨n, hn, hmax⟩ := S.exists_max_image id hfin (Set.nonempty_iff_ne_empty.mpr h)
  have hn0 : n ≠ 0 := by
    intro e
    simpa [e] using (hz n).mp hn
  have h3 : n * 3 ∈ S := by
    apply (hz _).mpr
    rw [pow_mul, pow_succ, sq]
    simp [Complex.mul_re, Complex.mul_im, (hz n).mp hn]
  have hle : n * 3 ≤ n := hmax _ h3
  omega
