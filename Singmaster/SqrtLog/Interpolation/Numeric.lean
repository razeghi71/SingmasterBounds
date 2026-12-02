/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib

/-!
# Numeric estimate for the interpolating statement

The final numeric inequality used in the proof of `InterpolatingStatement`:
both error terms are bounded by `exp (-ℓ ^ 3) / 2`, using `ℓ ≥ 3000`,
`ℓ ≥ 100 log x₀`, `N ≥ ℓ ^ 2` and the bounds on `m` and `c`.
-/

namespace Singmaster.SqrtLog

open Real

theorem interpNum_nine_le_exp_four : (9 : ℝ) ≤ Real.exp 4 := by
  have e2 : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ)
    linarith
  have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
    rw [← Real.exp_add]; norm_num
  rw [this]
  nlinarith

theorem interp_approx_numeric {ℓ x₀ c m : ℝ} {N : ℕ}
    (hx : 1000 ≤ x₀) (hℓ : 100 * Real.log x₀ ≤ ℓ) (hℓ3 : 3000 ≤ ℓ) (hN : ℓ ^ 2 ≤ N)
    (hm1 : x₀ / 2 ≤ m) (hm2 : m ≤ 3 * x₀ / 2)
    (hc1 : Real.exp (ℓ * x₀ / m) ≤ c) (hc2 : c ≤ 3 * x₀ / 2 * Real.exp (2 * ℓ)) :
    2 * c * Real.exp (-ℓ / 20) ^ (100 * N) + 4 * c * (m / (2 * c)) ^ (2 * (N + 1)) ≤
      Real.exp (-ℓ ^ 3) := by
  have hℓpos : 0 < ℓ := by linarith
  have hx0 : 0 < x₀ := by linarith
  have hm0 : 0 < m := by linarith
  have hcpos : 0 < c := lt_of_lt_of_le (Real.exp_pos _) hc1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNℓ : ℓ ^ 3 ≤ ℓ * N := by
    have := mul_le_mul_of_nonneg_left hN hℓpos.le
    nlinarith
  have hℓN0 : 0 ≤ ℓ * N := mul_nonneg hℓpos.le hN0
  have hx_le : x₀ ≤ Real.exp (ℓ / 100) := by
    calc x₀ = Real.exp (Real.log x₀) := (Real.exp_log hx0).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hm_le : m ≤ Real.exp (ℓ / 50) := by
    calc m ≤ 2 * x₀ := by linarith
      _ ≤ Real.exp 1 * Real.exp (ℓ / 100) :=
          mul_le_mul h2 hx_le hx0.le (Real.exp_pos _).le
      _ = Real.exp (1 + ℓ / 100) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (ℓ / 50) := Real.exp_le_exp.2 (by linarith)
  have hxm : 2 * ℓ / 3 ≤ ℓ * x₀ / m := by
    rw [le_div_iff₀ hm0]
    nlinarith [mul_le_mul_of_nonneg_left hm2 hℓpos.le]
  have hc3 : Real.exp (2 * ℓ / 3) ≤ c := le_trans (Real.exp_le_exp.2 hxm) hc1
  have hr : m / (2 * c) ≤ Real.exp (-(3 / 5) * ℓ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : Real.exp (ℓ / 50) ≤ Real.exp (-(3 / 5) * ℓ) * Real.exp (2 * ℓ / 3) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (-(3 / 5) * ℓ) * Real.exp (2 * ℓ / 3) ≤ Real.exp (-(3 / 5) * ℓ) * c :=
      mul_le_mul_of_nonneg_left hc3 (Real.exp_pos _).le
    have h5 : 0 < Real.exp (-(3 / 5) * ℓ) := Real.exp_pos _
    nlinarith [mul_pos h5 hcpos]
  have hr0 : 0 ≤ m / (2 * c) := by positivity
  have hq : Real.exp (-ℓ / 20) ^ (100 * N) ≤ Real.exp (-(6 / 5) * ℓ * N) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    push_cast
    nlinarith
  have hq2 : (m / (2 * c)) ^ (2 * (N + 1)) ≤ Real.exp (-(6 / 5) * ℓ * N) := by
    calc (m / (2 * c)) ^ (2 * (N + 1)) ≤ (Real.exp (-(3 / 5) * ℓ)) ^ (2 * (N + 1)) :=
          pow_le_pow_left₀ hr0 hr _
      _ = Real.exp (((2 * (N + 1) : ℕ) : ℝ) * (-(3 / 5) * ℓ)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(6 / 5) * ℓ * N) := Real.exp_le_exp.2 (by push_cast; nlinarith)
  have hE0 : 0 < Real.exp (-(6 / 5) * ℓ * N) := Real.exp_pos _
  have t1 : 2 * c * Real.exp (-ℓ / 20) ^ (100 * N) ≤
      2 * (3 * x₀ / 2 * Real.exp (2 * ℓ)) * Real.exp (-(6 / 5) * ℓ * N) :=
    mul_le_mul (by linarith) hq (pow_nonneg (Real.exp_pos _).le _) (by positivity)
  have t2 : 4 * c * (m / (2 * c)) ^ (2 * (N + 1)) ≤
      4 * (3 * x₀ / 2 * Real.exp (2 * ℓ)) * Real.exp (-(6 / 5) * ℓ * N) :=
    mul_le_mul (by linarith) hq2 (pow_nonneg hr0 _) (by positivity)
  have h9 : 9 * x₀ ≤ Real.exp 4 * Real.exp (ℓ / 100) := by
    have := mul_le_mul_of_nonneg_right interpNum_nine_le_exp_four (Real.exp_pos (ℓ / 100)).le
    nlinarith
  have hℓ2 : 9000000 ≤ ℓ ^ 2 := by nlinarith
  have hℓ3' : 9000000 * ℓ ≤ ℓ ^ 3 := by
    have := mul_le_mul_of_nonneg_right hℓ2 hℓpos.le
    nlinarith
  calc 2 * c * Real.exp (-ℓ / 20) ^ (100 * N) + 4 * c * (m / (2 * c)) ^ (2 * (N + 1))
      ≤ 2 * (3 * x₀ / 2 * Real.exp (2 * ℓ)) * Real.exp (-(6 / 5) * ℓ * N)
        + 4 * (3 * x₀ / 2 * Real.exp (2 * ℓ)) * Real.exp (-(6 / 5) * ℓ * N) := add_le_add t1 t2
    _ = (9 * x₀) * Real.exp (2 * ℓ) * Real.exp (-(6 / 5) * ℓ * N) := by ring
    _ ≤ (Real.exp 4 * Real.exp (ℓ / 100)) * Real.exp (2 * ℓ) * Real.exp (-(6 / 5) * ℓ * N) := by
        gcongr
    _ = Real.exp (4 + ℓ / 100 + 2 * ℓ + -(6 / 5) * ℓ * N) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (-ℓ ^ 3) := Real.exp_le_exp.2 (by nlinarith)

end Singmaster.SqrtLog
