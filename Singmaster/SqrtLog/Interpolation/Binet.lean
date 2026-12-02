/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Interpolation.Defs

/-!
# Binet bounds for the interpolating function

W pp. 5–7: (3.2), (3.3) and the bound on `μ(u) = u lg(1/u) + Log u + 1`. The hypothesis `hlg`
is the Binet bound of `StirlingStatement`.
-/

namespace Singmaster.SqrtLog

open Metric

lemma interp_binet_log2pi_lt : Real.log (2 * Real.pi) < 2 := by
  have hpi := Real.pi_lt_d2
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [Real.log_lt_iff_lt_exp (by positivity), h2]
  nlinarith

lemma interp_binet_log_le {r : ℝ} (hr : 0 < r) : Real.log r ≤ r / 8 + 1.1 := by
  have h8 : Real.log 8 < 2.08 := by
    have : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have := Real.log_le_sub_one_of_pos (show 0 < r / 8 by positivity)
  rw [Real.log_div hr.ne' (by norm_num)] at this
  linarith

lemma interp_binet_norm_log_le {z : ℂ} (hz : 0 < z.re) (h1 : 1 ≤ ‖z‖) :
    ‖Complex.log z‖ ≤ Real.log ‖z‖ + 1.575 := by
  have hlog : 0 ≤ Real.log ‖z‖ := Real.log_nonneg h1
  have h1' : |(Complex.log z).re| = Real.log ‖z‖ := by
    rw [Complex.log_re, abs_of_nonneg hlog]
  have h2 : |(Complex.log z).im| ≤ Real.pi / 2 := by
    rw [Complex.log_im]; exact Complex.abs_arg_le_pi_div_two_iff.mpr (le_of_lt hz)
  have h3 := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
  have hpi := Real.pi_lt_d2
  linarith

/-- The key estimate: `lg z/z - Log z + 1 = Log z/(2z) + log(2π)/(2z) + (lg z - σ z)/z`. -/
lemma interp_binet_key {lg : ℂ → ℂ}
    (hlg : ∀ z : ℂ, 0 < z.re → 1 ≤ ‖z‖ → ‖lg z - stirlingSigma z‖ ≤ 1 / ‖z‖)
    {z : ℂ} (hz : 0 < z.re) (h1 : 1 ≤ ‖z‖) :
    ‖lg z / z - Complex.log z + 1‖ ≤ (Real.log ‖z‖ + 18 / 5) / (2 * ‖z‖) + 1 / ‖z‖ ^ 2 := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hr : 0 < ‖z‖ := by linarith
  have eq : lg z / z - Complex.log z + 1 = Complex.log z / (2 * z)
      + (Real.log (2 * Real.pi) : ℂ) / (2 * z) + (lg z - stirlingSigma z) / z := by
    unfold stirlingSigma
    field_simp
    ring
  rw [eq]
  have hA := interp_binet_norm_log_le hz h1
  have hB : ‖(Real.log (2 * Real.pi) : ℂ)‖ ≤ 2 := by
    have hpos : 0 < Real.log (2 * Real.pi) := Real.log_pos (by linarith [Real.pi_gt_three])
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact interp_binet_log2pi_lt.le
  have hC := hlg z hz h1
  have e1 : ‖Complex.log z / (2 * z)‖ ≤ (Real.log ‖z‖ + 1.575) / (2 * ‖z‖) := by
    rw [norm_div, norm_mul]
    simp only [Complex.norm_ofNat]
    gcongr
  have e2 : ‖(Real.log (2 * Real.pi) : ℂ) / (2 * z)‖ ≤ 2 / (2 * ‖z‖) := by
    rw [norm_div, norm_mul]
    simp only [Complex.norm_ofNat]
    gcongr
  have e3 : ‖(lg z - stirlingSigma z) / z‖ ≤ 1 / ‖z‖ ^ 2 := by
    rw [norm_div, pow_two, ← div_div]
    gcongr
  calc _ ≤ ‖Complex.log z / (2 * z)‖ + ‖(Real.log (2 * Real.pi) : ℂ) / (2 * z)‖
        + ‖(lg z - stirlingSigma z) / z‖ := norm_add₃_le
    _ ≤ (Real.log ‖z‖ + 1.575) / (2 * ‖z‖) + 2 / (2 * ‖z‖) + 1 / ‖z‖ ^ 2 := by linarith
    _ = (Real.log ‖z‖ + 3.575) / (2 * ‖z‖) + 1 / ‖z‖ ^ 2 := by field_simp; ring
    _ ≤ _ := by
      have : (Real.log ‖z‖ + 3.575) / (2 * ‖z‖) ≤ (Real.log ‖z‖ + 18 / 5) / (2 * ‖z‖) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith

/-- (3.2). -/
theorem interp_binet_div {lg : ℂ → ℂ}
    (hlg : ∀ z : ℂ, 0 < z.re → 1 ≤ ‖z‖ → ‖lg z - stirlingSigma z‖ ≤ 1 / ‖z‖)
    {z : ℂ} (hz : 0 < z.re) (h20 : 20 ≤ ‖z‖) :
    ‖lg z / z - Complex.log z + 1‖ ≤ 1 / 2 := by
  have h1 : 1 ≤ ‖z‖ := by linarith
  refine (interp_binet_key hlg hz h1).trans ?_
  have hr : 0 < ‖z‖ := by linarith
  have hl := interp_binet_log_le hr
  have e1 : (Real.log ‖z‖ + 18 / 5) / (2 * ‖z‖) ≤ (‖z‖ / 8 + 4.7) / (2 * ‖z‖) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have e2 : (‖z‖ / 8 + 4.7) / (2 * ‖z‖) ≤ 1 / 16 + 0.12 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have e3 : 1 / ‖z‖ ^ 2 ≤ 1 / 20 ^ 2 := by gcongr
  norm_num at e2 e3 ⊢
  linarith

lemma interp_binet_re_diff (lg : ℂ → ℂ) (z : ℂ) :
    (lg z / z).re = Real.log ‖z‖ - 1 + (lg z / z - Complex.log z + 1).re := by
  simp [Complex.log_re]

/-- (3.3), lower bound on `Ω = {Re z > x₀/3, ‖z‖ < 5x₀/2}` -/
theorem interp_re_g_lower {lg : ℂ → ℂ}
    (hlg : ∀ z : ℂ, 0 < z.re → 1 ≤ ‖z‖ → ‖lg z - stirlingSigma z‖ ≤ 1 / ‖z‖)
    {L ℓ : ℝ} {x₀ : ℕ} (hx : (1000 : ℝ) ≤ x₀) (hℓ : 0 ≤ ℓ) (hL : L = ℓ * x₀) {z : ℂ}
    (hz1 : (x₀ : ℝ) / 3 < z.re) (hz2 : ‖z‖ < 5 * (x₀ : ℝ) / 2) :
    ℓ / 19 + Real.log ‖z‖ - 3 / 2 ≤ (interpG L lg z).re := by
  have hre : 0 < z.re := by linarith
  have hre_le : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have h20 : 20 ≤ ‖z‖ := by linarith
  have hr : 0 < ‖z‖ := by linarith
  have hbin := interp_binet_div hlg hre h20
  have hdiff := interp_binet_re_diff lg z
  have hre_bound : -(1 / 2) ≤ (lg z / z - Complex.log z + 1).re := by
    have := Complex.abs_re_le_norm (lg z / z - Complex.log z + 1)
    have := neg_abs_le (lg z / z - Complex.log z + 1).re
    linarith
  have hsplit : (interpG L lg z).re = ((L : ℂ) / z).re + (lg z / z).re := by
    unfold interpG
    rw [add_div, Complex.add_re]
  have hLz : (((L : ℝ) : ℂ) / z).re = L * z.re / ‖z‖ ^ 2 := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul]
    field_simp
    simp
  have hx0 : (0 : ℝ) < x₀ := by linarith
  have hlow : ℓ / 19 ≤ L * z.re / ‖z‖ ^ 2 := by
    rw [hL, le_div_iff₀ (by positivity)]
    have h1 : ℓ * x₀ * z.re ≥ ℓ * x₀ * (x₀ / 3) := by gcongr
    have h2 : ‖z‖ ^ 2 ≤ (5 * x₀ / 2) ^ 2 := by gcongr
    have h3 : ℓ / 19 * ‖z‖ ^ 2 ≤ ℓ / 19 * (5 * x₀ / 2) ^ 2 := by gcongr
    nlinarith [mul_nonneg hℓ hx0.le, mul_nonneg (mul_nonneg hℓ hx0.le) hx0.le]
  rw [hsplit, hLz, hdiff]
  linarith

/-- (3.3), upper bound on `Δ = closedBall x₀ (x₀/2)` -/
theorem interp_re_g_upper {lg : ℂ → ℂ}
    (hlg : ∀ z : ℂ, 0 < z.re → 1 ≤ ‖z‖ → ‖lg z - stirlingSigma z‖ ≤ 1 / ‖z‖)
    {L ℓ : ℝ} {x₀ : ℕ} (hx : (1000 : ℝ) ≤ x₀) (hℓ : 0 ≤ ℓ) (hL : L = ℓ * x₀) {z : ℂ}
    (hz : z ∈ Metric.closedBall (x₀ : ℂ) ((x₀ : ℝ) / 2)) :
    (interpG L lg z).re ≤ 2 * ℓ + Real.log ‖z‖ - 1 / 2 := by
  have hx0 : (0 : ℝ) < x₀ := by linarith
  rw [mem_closedBall, dist_eq_norm] at hz
  have hre1 : |(z - x₀).re| ≤ (x₀ : ℝ) / 2 := (Complex.abs_re_le_norm _).trans hz
  have hre2 : (z - x₀).re = z.re - x₀ := by simp
  have hre : (x₀ : ℝ) / 2 ≤ z.re := by
    have := neg_abs_le (z - x₀).re
    linarith
  have hre0 : 0 < z.re := by linarith
  have hnorm : (x₀ : ℝ) / 2 ≤ ‖z‖ := hre.trans (Complex.re_le_norm z)
  have h20 : 20 ≤ ‖z‖ := by linarith
  have hr : 0 < ‖z‖ := by linarith
  have hbin := interp_binet_div hlg hre0 h20
  have hdiff := interp_binet_re_diff lg z
  have hre_bound : (lg z / z - Complex.log z + 1).re ≤ 1 / 2 :=
    (Complex.re_le_norm _).trans hbin
  have hsplit : (interpG L lg z).re = ((L : ℂ) / z).re + (lg z / z).re := by
    unfold interpG
    rw [add_div, Complex.add_re]
  have hLz : (((L : ℝ) : ℂ) / z).re ≤ 2 * ℓ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by rw [hL]; positivity),
      div_le_iff₀ hr, hL]
    nlinarith [mul_nonneg hℓ hx0.le]
  rw [hsplit, hdiff]
  linarith

/-- bound on `μ(u) = u lg(1/u) + Log u + 1` on `U = closedBall (1/x₀) (1/(2x₀))` -/
theorem interp_mu_bound {lg : ℂ → ℂ}
    (hlg : ∀ z : ℂ, 0 < z.re → 1 ≤ ‖z‖ → ‖lg z - stirlingSigma z‖ ≤ 1 / ‖z‖)
    {x₀ : ℕ} (hx : (1000 : ℝ) ≤ x₀) {u : ℂ}
    (hu : u ∈ Metric.closedBall ((x₀ : ℂ)⁻¹) (((x₀ : ℝ))⁻¹ / 2)) :
    ‖u * lg u⁻¹ + Complex.log u + 1‖ ≤ (9 + 3 / 4 * Real.log x₀) / x₀ := by
  have hx0 : (0 : ℝ) < x₀ := by linarith
  rw [mem_closedBall, dist_eq_norm] at hu
  have hcast : ((x₀ : ℂ)⁻¹) = (((x₀ : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  have hu1 : |(u - (x₀ : ℂ)⁻¹).re| ≤ (x₀ : ℝ)⁻¹ / 2 := (Complex.abs_re_le_norm _).trans hu
  have hre2 : (u - (x₀ : ℂ)⁻¹).re = u.re - (x₀ : ℝ)⁻¹ := by simp
  have hxinv : (0 : ℝ) < (x₀ : ℝ)⁻¹ := by positivity
  have hure : (x₀ : ℝ)⁻¹ / 2 ≤ u.re := by
    have := neg_abs_le (u - (x₀ : ℂ)⁻¹).re
    linarith
  have hu0re : 0 < u.re := by linarith
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu0re
  have hnu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hnx : ‖(x₀ : ℂ)⁻¹‖ = (x₀ : ℝ)⁻¹ := by simp
  have hnu_up : ‖u‖ ≤ 3 / 2 * (x₀ : ℝ)⁻¹ := by
    have := norm_le_norm_add_norm_sub' u ((x₀ : ℂ)⁻¹)
    have h3 := norm_sub_norm_le u ((x₀ : ℂ)⁻¹)
    linarith
  have hnu_lo : (x₀ : ℝ)⁻¹ / 2 ≤ ‖u‖ := by
    have h3 := norm_sub_norm_le ((x₀ : ℂ)⁻¹) u
    rw [norm_sub_rev] at h3
    linarith
  set z : ℂ := u⁻¹ with hzdef
  have hzu : z⁻¹ = u := inv_inv u
  have hzre : 0 < z.re := by
    rw [hzdef, Complex.inv_re]
    exact div_pos hu0re (Complex.normSq_pos.mpr hu0)
  have hzn : ‖z‖ = ‖u‖⁻¹ := by rw [hzdef, norm_inv]
  have hz_up : ‖z‖ ≤ 2 * x₀ := by
    rw [hzn, inv_le_comm₀ hnu_pos (by positivity)]
    rw [mul_inv]; simpa [div_eq_inv_mul] using hnu_lo
  have hz_lo : 2 * (x₀ : ℝ) / 3 ≤ ‖z‖ := by
    rw [hzn, le_inv_comm₀ (by positivity) hnu_pos]
    calc ‖u‖ ≤ 3 / 2 * (x₀ : ℝ)⁻¹ := hnu_up
      _ = (2 * (x₀ : ℝ) / 3)⁻¹ := by field_simp
  have hz1 : 1 ≤ ‖z‖ := by linarith
  have harg : z.arg ≠ Real.pi := by
    intro h
    rw [Complex.arg_eq_pi_iff] at h
    linarith [h.1]
  have hlogu : Complex.log u = -Complex.log z := by
    have := Complex.log_inv z harg
    rwa [hzu] at this
  have heq : u * lg u⁻¹ + Complex.log u + 1 = lg z / z - Complex.log z + 1 := by
    rw [hlogu, div_eq_inv_mul, hzu]
    ring
  rw [heq]
  refine (interp_binet_key hlg hzre hz1).trans ?_
  have hr : 0 < ‖z‖ := by linarith
  have hlog_up : Real.log ‖z‖ ≤ Real.log x₀ + 0.7 := by
    have := Real.log_le_log hr hz_up
    rw [Real.log_mul (by norm_num) hx0.ne'] at this
    have := Real.log_two_lt_d9
    linarith
  have hlog0 : 0 ≤ Real.log x₀ := Real.log_nonneg (by linarith)
  have e1 : (Real.log ‖z‖ + 18 / 5) / (2 * ‖z‖) ≤ (Real.log x₀ + 4.3) / (4 * x₀ / 3) := by
    have : (Real.log ‖z‖ + 18 / 5) / (2 * ‖z‖) ≤ (Real.log x₀ + 4.3) / (2 * ‖z‖) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine this.trans ?_
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  have e2 : 1 / ‖z‖ ^ 2 ≤ 3 / 2 / x₀ := by
    have : 1 / ‖z‖ ^ 2 ≤ 1 / ‖z‖ := by
      rw [div_le_div_iff₀ (by positivity) hr]
      nlinarith
    refine this.trans ?_
    rw [div_le_div_iff₀ hr hx0]
    linarith
  have e3 : (Real.log x₀ + 4.3) / (4 * x₀ / 3) = (3 / 4 * Real.log x₀ + 3.225) / x₀ := by
    field_simp; ring
  rw [e3] at e1
  have : (3 / 4 * Real.log x₀ + 3.225) / x₀ + 3 / 2 / x₀ ≤ (9 + 3 / 4 * Real.log x₀) / x₀ := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hx0.le
  linarith

end Singmaster.SqrtLog
