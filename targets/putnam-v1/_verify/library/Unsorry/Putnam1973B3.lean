import Mathlib

open Nat Set MeasureTheory Topology Filter

theorem putnam_1973_b3 (p : ℕ)
(pgt1 : p > 1)
(hprime : ∀ x ∈ Set.Ico 0 p, Nat.Prime (x^2 - x + p))
: ∃! triple : ℤ × ℤ × ℤ, let (a,b,c) := triple; b^2 - 4*a*c = 1 - 4*p ∧ 0 < a ∧ a ≤ c ∧ -a ≤ b ∧ b < a := by
  refine ⟨(1, -1, p), ?_, ?_⟩
  · change (-1 : ℤ)^2 - 4 * 1 * p = 1 - 4 * p ∧ _
    refine ⟨by ring, by norm_num, ?_, by norm_num, by norm_num⟩
    omega
  rintro ⟨a, b, c⟩ ⟨hd, ha, hac, hl, hu⟩
  -- Reduction gives 3a² ≤ 4p - 1, so the index used below is within range.
  have hbound : 3 * a ^ 2 ≤ 4 * (p : ℤ) - 1 := by
    nlinarith [mul_nonneg (show 0 ≤ a - b by omega) (show 0 ≤ a + b by omega),
      mul_nonneg ha.le (sub_nonneg.mpr hac)]
  have hap : a < (p : ℤ) := by
    by_contra! h
    nlinarith [mul_nonneg ha.le (show 0 ≤ a - 2 by omega)]
  -- The discriminant forces |b| to be odd. Write it as 2x - 1.
  let x := (b.natAbs + 1) / 2
  have hsq : (b.natAbs : ℤ) ^ 2 = b ^ 2 := by simp [sq_abs]
  have hx : (b.natAbs : ℤ) = 2 * (x : ℤ) - 1 := by
    by_contra h
    have he : (b.natAbs : ℤ) = 2 * (x : ℤ) := by omega
    rw [he] at hsq
    have : 4 * ((x : ℤ) ^ 2 - a * c + p) = 1 := by linarith
    omega
  have hprime' := hprime x ⟨Nat.zero_le _, by omega⟩
  have heq : x ^ 2 - x + p = a.toNat * c.toNat := by
    have hxx : x ≤ x ^ 2 := by nlinarith
    zify [hxx]
    rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg (ha.le.trans hac)]
    rw [hx] at hsq
    linarith
  rw [heq] at hprime'
  have ha' : a = 1 := by
    rcases Nat.prime_mul_iff.mp hprime' with ⟨_, hc⟩ | ⟨_, h⟩ <;> omega
  subst a
  have hb : b = -1 := by omega
  subst b
  have hc : c = (p : ℤ) := by linarith
  subst c
  rfl
