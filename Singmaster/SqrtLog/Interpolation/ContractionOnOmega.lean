/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Interpolation.Holomorphy
import Singmaster.SqrtLog.Interpolation.Binet
import Singmaster.SqrtLog.Interpolation.Contraction

/-!
# The contraction estimate (3.5) on `Ω`

`∑_{j=1}^N 2j e^{2j} ‖a_j(z)‖ ≤ e^{-ℓ/20}` for `z ∈ Ω`, `N = ⌊x₀/8⌋ + ⌈ℓ²⌉`: the abstract estimate
`interp_contraction` fed with the Bernoulli bounds `norm_powPoly_le_small`, `norm_powPoly_le_big`
and the lower bound for `Re g` (3.3).
-/

namespace Singmaster.SqrtLog

theorem interp_exp30_ge : (1000 : ℝ) ≤ Real.exp 30 := by
  have h : (2 : ℝ) ^ 30 ≤ Real.exp 30 := by
    have := Real.exp_one_gt_d9
    calc (2 : ℝ) ^ 30 = (2 : ℝ) ^ (30 : ℕ) := by norm_num
      _ ≤ (Real.exp 1) ^ (30 : ℕ) := pow_le_pow_left₀ (by norm_num) (by linarith) 30
      _ = Real.exp 30 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 : (1000 : ℝ) ≤ (2 : ℝ) ^ 30 := by norm_num
  linarith

theorem interp_sum_le {lg : ℂ → ℂ}
    (hlg : ∀ z : ℂ, 0 < z.re → 1 ≤ ‖z‖ → ‖lg z - stirlingSigma z‖ ≤ 1 / ‖z‖)
    {L ℓ : ℝ} {x₀ : ℕ} (hx : Real.exp 30 ≤ (x₀ : ℝ)) (hℓ : 100 * Real.log x₀ ≤ ℓ)
    (hL : L = ℓ * x₀) {z : ℂ} (hz : z ∈ interpOmega x₀) :
    ∑ j ∈ Finset.Icc 1 (x₀ / 8 + ⌈ℓ ^ 2⌉₊),
      2 * (j : ℝ) * Real.exp (2 * j) * ‖interpA L lg j z‖ ≤ Real.exp (-ℓ / 20) := by
  have hx1000 : (1000 : ℝ) ≤ x₀ := interp_exp30_ge.trans hx
  have hlogx : (30 : ℝ) ≤ Real.log x₀ := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact hx
  have hℓ0 : 0 ≤ ℓ := by linarith
  obtain ⟨hz1, hz2⟩ := hz
  have hzn : 1 ≤ ‖z‖ := by
    have := Complex.re_le_norm z
    linarith
  refine interp_contraction x₀ ℓ z (interpG L lg z) (fun j => powPoly j z) hx hℓ hz1 hz2
    (interp_re_g_lower hlg hx1000 hℓ0 hL hz1 hz2) ?_ ?_
  · intro j hj1 hj8
    have hj8' : (j : ℝ) ≤ x₀ / 8 := by
      have : (j : ℝ) ≤ ((x₀ / 8 : ℕ) : ℝ) := by exact_mod_cast hj8
      exact this.trans (Nat.cast_div_le.trans (by norm_num))
    have hpi := Real.pi_gt_d2
    have h2j : ((2 * j + 1 : ℕ) : ℝ) ≤ (x₀ : ℝ) / 4 + 1 := by
      push_cast; linarith
    refine norm_powPoly_le_small j z hzn ?_ ?_
    · have h1 : ((z + 1) / 2).re ≤ ‖(z + 1) / 2‖ := Complex.re_le_norm _
      have h2 : ((z + 1) / 2).re = (z.re + 1) / 2 := by simp
      nlinarith
    · have h1 : -((1 - z) / 2).re ≤ ‖(1 - z) / 2‖ := by
        have := Complex.abs_re_le_norm ((1 - z) / 2)
        linarith [neg_abs_le ((1 - z) / 2).re]
      have h2 : ((1 - z) / 2).re = (1 - z.re) / 2 := by simp
      nlinarith
  · intro j _
    exact norm_powPoly_le_big j z

end Singmaster.SqrtLog
