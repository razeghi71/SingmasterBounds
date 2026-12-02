/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib

/-!
# Lemma 5.1: the combinatorial product bound `∏_h ρ_h ≤ (k+1) 2^{4k+2}`

With `ρ_h = (h + j + 1/2) / max (|h - j| - 1/2, 1/2)` (W p. 9), `prod_rho_le` proves
`∏_{h ≤ k} ρ_h ≤ (k+1) 2^{4k+2}` by comparing `ρ_h` with `2 (h + j + 1) / max (|h - j|, 1)` and
evaluating the product of the denominators as `j! (k - j)!`.
-/

namespace Singmaster.SqrtLog.Lemma51

/-- The ratio `ρ_h = (h + j + 1/2) / max (|h - j| - 1/2, 1/2)` of W p. 9. -/
noncomputable def rho (j h : ℕ) : ℝ :=
  ((h : ℝ) + j + 1 / 2) / max (|(h : ℝ) - j| - 1 / 2) (1 / 2)

lemma rho_ge_one (j h : ℕ) : 1 ≤ rho j h := by
  unfold rho
  have hpos : 0 < max (|(h : ℝ) - j| - 1 / 2) (1 / 2) := lt_max_of_lt_right (by norm_num)
  rw [le_div_iff₀ hpos, one_mul]
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have h1 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine max_le ?_ (by linarith)
  have := abs_le.mp (le_refl |(h : ℝ) - j|)
  rcases abs_cases ((h : ℝ) - j) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith

/-- Integer-valued denominator `max (|h - j|, 1)`. -/
def Dn (j h : ℕ) : ℕ := if h < j then j - h else if j < h then h - j else 1

lemma Dn_pos (j h : ℕ) : 0 < Dn j h := by
  unfold Dn; split_ifs <;> omega

lemma rho_le (j h : ℕ) : rho j h ≤ 2 * ((h : ℝ) + j + 1) / (Dn j h : ℝ) := by
  unfold rho
  have hD : (0 : ℝ) < Dn j h := by exact_mod_cast Dn_pos j h
  have hden : (Dn j h : ℝ) / 2 ≤ max (|(h : ℝ) - j| - 1 / 2) (1 / 2) := by
    unfold Dn
    split_ifs with h1 h2
    · have : |(h : ℝ) - j| = ((j - h : ℕ) : ℝ) := by
        rw [Nat.cast_sub h1.le, abs_sub_comm]
        exact abs_of_nonneg (by have : (h : ℝ) ≤ j := by exact_mod_cast h1.le
                                linarith)
      rw [this]
      have : (1 : ℝ) ≤ ((j - h : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j - h)
      exact le_max_of_le_left (by linarith)
    · have : |(h : ℝ) - j| = ((h - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub h2.le]
        exact abs_of_nonneg (by have : (j : ℝ) ≤ h := by exact_mod_cast h2.le
                                linarith)
      rw [this]
      have : (1 : ℝ) ≤ ((h - j : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ h - j)
      exact le_max_of_le_left (by linarith)
    · have : h = j := by omega
      subst this
      simp
  have hpos : 0 < max (|(h : ℝ) - j| - 1 / 2) (1 / 2) := lt_max_of_lt_right (by norm_num)
  rw [div_le_div_iff₀ hpos hD]
  have h0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have h1 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

lemma prod_shift_factorial (j m : ℕ) :
    (j.factorial : ℝ) * ∏ h ∈ Finset.range m, ((h : ℝ) + j + 1) = ((m + j).factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, show m + 1 + j = (m + j) + 1 by ring, Nat.factorial_succ]
    push_cast
    rw [← ih]
    ring

lemma prod_Dn (j m : ℕ) : ∏ h ∈ Finset.range (j + 1 + m), Dn j h = j.factorial * m.factorial := by
  induction m with
  | zero =>
    rw [add_zero, Finset.prod_range_succ]
    have h1 : Dn j j = 1 := by simp [Dn]
    have h2 : ∏ h ∈ Finset.range j, Dn j h = ∏ h ∈ Finset.range j, (h + 1) := by
      rw [← Finset.prod_range_reflect (fun h => h + 1) j]
      refine Finset.prod_congr rfl (fun h hh => ?_)
      have := Finset.mem_range.mp hh
      simp only [Dn, ite_eq_left this]
      omega
    rw [h1, h2, ← Nat.factorial_eq_prod_range_add_one]
    simp
  | succ m ih =>
    rw [show j + 1 + (m + 1) = (j + 1 + m) + 1 by ring, Finset.prod_range_succ, ih]
    have : Dn j (j + 1 + m) = m + 1 := by
      simp only [Dn]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      omega
    rw [this, Nat.factorial_succ]
    ring

lemma fact_split (k j : ℕ) (hj : j ≤ k) :
    (k + j + 1).factorial = (k + 1) * (k + j + 1).choose j * k.choose j *
      (j.factorial * j.factorial * (k - j).factorial) := by
  have h1 := @Nat.choose_mul_factorial_mul_factorial (k + j + 1) j (by omega)
  have h2 := @Nat.choose_mul_factorial_mul_factorial k j hj
  rw [show k + j + 1 - j = k + 1 by omega, Nat.factorial_succ] at h1
  rw [← h1, ← h2]
  ring

/-- The bound `∏_{h ≤ k} ρ_h ≤ (k+1) 2^{4k+2}` of W p. 9. -/
lemma prod_rho_le (k j : ℕ) (hj : j ≤ k) :
    ∏ h ∈ Finset.range (k + 1), rho j h ≤ ((k : ℝ) + 1) * 2 ^ (4 * k + 2) := by
  have hstep : ∏ h ∈ Finset.range (k + 1), rho j h ≤
      ∏ h ∈ Finset.range (k + 1), (2 * ((h : ℝ) + j + 1) / (Dn j h : ℝ)) :=
    Finset.prod_le_prod₀ (fun h _ => by have := rho_ge_one j h; linarith) (fun h _ => rho_le j h)
  refine hstep.trans ?_
  obtain ⟨m, rfl⟩ : ∃ m, k = j + m := ⟨k - j, by omega⟩
  have hB : ∏ h ∈ Finset.range (j + m + 1), (Dn j h : ℝ) = (j.factorial : ℝ) * m.factorial := by
    have := prod_Dn j m
    rw [show j + 1 + m = j + m + 1 by ring] at this
    exact_mod_cast this
  have hA := prod_shift_factorial j (j + m + 1)
  have hsplit := fact_split (j + m) j (by omega)
  rw [show j + m - j = m by omega] at hsplit
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hB]
  have hjf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hmf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hsplit' : ((j + m + j + 1).factorial : ℝ) = ((j + m : ℕ) + 1 : ℝ) *
      ((j + m + j + 1).choose j : ℕ) * ((j + m).choose j : ℕ) *
      ((j.factorial : ℝ) * j.factorial * m.factorial) := by exact_mod_cast hsplit
  have hA' : (j.factorial : ℝ) * ∏ h ∈ Finset.range (j + m + 1), ((h : ℝ) + j + 1) =
      ((j + m + j + 1).factorial : ℝ) := by
    rw [hA]; congr 2; ring
  have hval : (∏ h ∈ Finset.range (j + m + 1), ((h : ℝ) + j + 1)) /
      ((j.factorial : ℝ) * m.factorial) =
      ((j + m : ℕ) + 1 : ℝ) * ((j + m + j + 1).choose j : ℕ) * ((j + m).choose j : ℕ) := by
    rw [div_eq_iff (by positivity)]
    have : (j.factorial : ℝ) * ((∏ h ∈ Finset.range (j + m + 1), ((h : ℝ) + j + 1)) -
        ((j + m : ℕ) + 1 : ℝ) * ((j + m + j + 1).choose j : ℕ) * ((j + m).choose j : ℕ) *
        ((j.factorial : ℝ) * m.factorial)) = 0 := by
      rw [mul_sub, hA', hsplit']
      ring
    have h0 := (mul_eq_zero.mp this).resolve_left hjf.ne'
    linarith
  rw [mul_div_assoc, hval]
  have c1 : (((j + m + j + 1).choose j : ℕ) : ℝ) ≤ 2 ^ (j + m + j + 1) := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  have c2 : (((j + m).choose j : ℕ) : ℝ) ≤ 2 ^ (j + m) := by
    exact_mod_cast Nat.choose_le_two_pow _ _
  have hk : (0 : ℝ) ≤ ((j + m : ℕ) : ℝ) + 1 := by positivity
  have c3 : (2 : ℝ) ^ (j + m + 1) * 2 ^ (j + m + j + 1) * 2 ^ (j + m) ≤ 2 ^ (4 * (j + m) + 2) := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc (2 : ℝ) ^ (j + m + 1) * (((j + m : ℕ) + 1 : ℝ) * ((j + m + j + 1).choose j : ℕ) *
        ((j + m).choose j : ℕ))
      ≤ 2 ^ (j + m + 1) * (((j + m : ℕ) + 1 : ℝ) * 2 ^ (j + m + j + 1) * 2 ^ (j + m)) := by
        gcongr
    _ = ((j + m : ℕ) + 1 : ℝ) * (2 ^ (j + m + 1) * 2 ^ (j + m + j + 1) * 2 ^ (j + m)) := by ring
    _ ≤ ((j + m : ℕ) + 1 : ℝ) * 2 ^ (4 * (j + m) + 2) := by gcongr

end Singmaster.SqrtLog.Lemma51
