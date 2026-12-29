import Mathlib

open scoped Finset

namespace Imo2021P6

-- Removing the low digit leaves the value of the remaining digits times m.
private lemma digits_succ {m n : ℕ} (d : Fin (n + 1) → Fin m) :
    ∑ k, (d k).val * m ^ k.val =
      (d 0).val + m * ∑ k : Fin n, (d k.succ).val * m ^ k.val := by
  rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
  refine congrArg ((d 0).val + ·) (Finset.sum_congr rfl fun k _ => ?_)
  rw [Fin.val_succ, pow_succ]
  ring

private lemma digits_injective {m : ℕ} (hm : 0 < m) (n : ℕ) :
    Function.Injective (fun d : Fin n → Fin m => ∑ k, (d k).val * m ^ k.val) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro d e h
    dsimp only at h
    rw [digits_succ, digits_succ] at h
    have low := congrArg (· % m) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (d 0).isLt,
      Nat.mod_eq_of_lt (e 0).isLt] at low
    rw [low] at h
    have tail : (fun i : Fin n => d i.succ) = fun i => e i.succ :=
      ih (Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h))
    funext i
    exact Fin.cases (Fin.ext low) (fun j => congrFun tail j) i

-- Count each element once for each chosen copy of a subset containing it.
private def weight {m : ℕ} (B : Fin m → Finset ℤ) (d : Fin m → Fin m) (a : ℤ) :=
  ∑ k, if a ∈ B k then (d k).val else 0

private lemma total {m : ℕ} (A : Finset ℤ) (B : Fin m → Finset ℤ)
    (hBA : ∀ i, B i ⊆ A) (hB : ∀ k, ∑ i ∈ B k, i = m ^ ((k : ℕ) + 1))
    (d : Fin m → Fin m) :
    ∑ a ∈ A, (weight B d a : ℤ) * a = (m : ℤ) * ↑(∑ k, (d k).val * m ^ k.val) := by
  simp only [weight, Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfilter : A.filter (· ∈ B k) = B k := by
    ext a
    exact Finset.mem_filter.trans (and_iff_right_of_imp (fun h => hBA k h))
  simp only [Nat.cast_ite, Nat.cast_zero, ite_mul, zero_mul, ← Finset.sum_filter,
    hfilter, Nat.cast_mul, Nat.cast_pow]
  rw [← Finset.mul_sum (B k) (fun a => a) _, hB, pow_succ]
  ring

end Imo2021P6

open Imo2021P6

theorem imo2021p6 {m : ℕ} (hm : 2 ≤ m) (A : Finset ℤ) (B : Fin m → Finset ℤ) (hBA : ∀ i, B i ⊆ A)
    (hB : ∀ k, ∑ i ∈ B k, i = m ^ ((k : ℕ) + 1)) : (m : ℚ) / 2 ≤ #A := by
  have pos : 0 < m := by omega
  have bound (d : Fin m → Fin m) (a : ℤ) : weight B d a < m * m := by
    calc
      _ ≤ ∑ _ : Fin m, (m - 1) := by
        apply Finset.sum_le_sum
        intro k _
        split
        · exact Nat.le_sub_one_of_lt (d k).isLt
        · exact Nat.zero_le _
      _ = m * (m - 1) := by simp
      _ < _ := Nat.mul_lt_mul_of_pos_left (by omega) pos
  let code (d : Fin m → Fin m) (a : A) : Fin (m * m) :=
    ⟨weight B d a, bound d a⟩
  have inj : Function.Injective code := by
    intro d e he
    have h : ∑ a ∈ A, (weight B d a : ℤ) * a = ∑ a ∈ A, (weight B e a : ℤ) * a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have eq : weight B d a = weight B e a := congrArg Fin.val (congrFun he ⟨a, ha⟩)
      rw [eq]
    rw [total A B hBA hB, total A B hBA hB] at h
    apply digits_injective pos m
    exact_mod_cast mul_left_cancel₀ (by positivity : (m : ℤ) ≠ 0) h
  have h := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at h
  rw [← pow_two, ← pow_mul] at h
  have size := (Nat.pow_le_pow_iff_right (show 1 < m from hm)).mp h
  rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 2), mul_comm]
  exact_mod_cast size
