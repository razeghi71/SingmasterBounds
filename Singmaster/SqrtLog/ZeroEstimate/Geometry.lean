/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.ZeroEstimate.Defs

/-!
# Geometry and algebra of the near-zeros

* `geom_pt`, `geom_sep`: the facts about points `z ∈ D(x₀, x₀ / (4 a₀))` used in W p. 10
  (`3x₀/4 ≤ |z| ≤ 2x₀`, `Re (1/z) ≥ 0`, `|1/z - u₀| ≤ h/3`, and the separation (6.3)).
* `near_zero_alg`: the computation (6.8) of W: if `∑ A_b(z) w^b = 0` and `w` is close to `F(z)`,
  then `∑ Q_j(u) E^j` is small.
-/

namespace Singmaster.SqrtLog

open Metric Polynomial

theorem geom_pt {a₀ x₀ : ℝ} (ha : 280 ≤ a₀) (hx : 1 ≤ x₀) {z : ℂ}
    (hz : z ∈ closedBall (x₀ : ℂ) (x₀ / (4 * a₀))) :
    z ≠ 0 ∧ 3 * x₀ / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * x₀ ∧ 0 ≤ (z⁻¹).re ∧
      ‖z⁻¹ - (x₀ : ℂ)⁻¹‖ ≤ 1 / (3 * a₀ * x₀) ∧ ‖z⁻¹‖ ≤ 2 := by
  rw [mem_closedBall, dist_eq_norm] at hz
  have hxpos : 0 < x₀ := by linarith
  have hδ : x₀ / (4 * a₀) ≤ x₀ / 1120 := by
    apply div_le_div_of_nonneg_left hxpos.le (by norm_num) (by linarith)
  have hxn : ‖(x₀ : ℂ)‖ = x₀ := by simp [abs_of_pos hxpos]
  have h1 : x₀ - x₀ / 1120 ≤ ‖z‖ := by
    have := norm_sub_norm_le (x₀ : ℂ) z
    rw [norm_sub_rev, hxn] at this
    linarith
  have h2 : ‖z‖ ≤ x₀ + x₀ / 1120 := by
    have := norm_le_norm_add_norm_sub' z (x₀ : ℂ)
    have h3 : ‖z‖ ≤ ‖(x₀ : ℂ)‖ + ‖z - x₀‖ := by
      calc ‖z‖ = ‖(x₀ : ℂ) + (z - x₀)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [hxn] at h3
    linarith
  have hre : x₀ - x₀ / 1120 ≤ z.re := by
    have := Complex.abs_re_le_norm (z - x₀)
    have h4 : (z - x₀).re = z.re - x₀ := by simp
    rw [h4] at this
    have := neg_abs_le (z.re - x₀)
    linarith
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at h1
    linarith
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  refine ⟨hz0, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [Complex.inv_re]
    exact div_nonneg (by linarith) (Complex.normSq_nonneg _)
  · have h5 : z⁻¹ - (x₀ : ℂ)⁻¹ = ((x₀ : ℂ) - z) / (z * x₀) := by
      have hx0 : (x₀ : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
      field_simp
    rw [h5, norm_div, norm_mul, hxn, norm_sub_rev, div_le_div_iff₀ (by positivity) (by positivity)]
    have h6 : ‖z - (x₀ : ℂ)‖ ≤ x₀ / (4 * a₀) := hz
    have h7 : 3 * x₀ / 4 ≤ ‖z‖ := by linarith
    have : ‖z - (x₀ : ℂ)‖ * (3 * a₀ * x₀) ≤ x₀ / (4 * a₀) * (3 * a₀ * x₀) :=
      mul_le_mul_of_nonneg_right h6 (by positivity)
    have h8 : x₀ / (4 * a₀) * (3 * a₀ * x₀) = 3 * x₀ ^ 2 / 4 := by field_simp
    have h9 : 3 * x₀ ^ 2 / 4 ≤ ‖z‖ * x₀ := by nlinarith
    linarith
  · rw [norm_inv]
    have : 3 * x₀ / 4 ≤ ‖z‖ := by linarith
    rw [inv_le_comm₀ hzpos (by norm_num)]
    have : (2 : ℝ)⁻¹ ≤ 3 * x₀ / 4 := by linarith
    linarith

theorem geom_sep {a₀ x₀ : ℝ} (ha : 280 ≤ a₀) (hx : 1 ≤ x₀) {z z' : ℂ}
    (hz : z ∈ closedBall (x₀ : ℂ) (x₀ / (4 * a₀)))
    (hz' : z' ∈ closedBall (x₀ : ℂ) (x₀ / (4 * a₀))) (hd : 1 ≤ ‖z - z'‖) :
    5 / x₀ ≤ ‖z⁻¹ - z'⁻¹‖ * (a₀ * x₀) := by
  obtain ⟨hz0, h1, h2, -⟩ := geom_pt ha hx hz
  obtain ⟨hz0', h1', h2', -⟩ := geom_pt ha hx hz'
  have hxpos : 0 < x₀ := by linarith
  have h5 : z⁻¹ - z'⁻¹ = (z' - z) / (z * z') := by field_simp
  rw [h5, norm_div, norm_mul, norm_sub_rev]
  have hzz : ‖z‖ * ‖z'‖ ≤ 4 * x₀ ^ 2 := by
    calc ‖z‖ * ‖z'‖ ≤ (2 * x₀) * (2 * x₀) :=
          mul_le_mul h2 h2' (norm_nonneg _) (by linarith)
      _ = 4 * x₀ ^ 2 := by ring
  have hpos : 0 < ‖z‖ * ‖z'‖ := by
    have : 0 < ‖z‖ := by linarith
    have : 0 < ‖z'‖ := by linarith
    positivity
  have h6 : 1 / (4 * x₀ ^ 2) ≤ ‖z - z'‖ / (‖z‖ * ‖z'‖) := by
    rw [div_le_div_iff₀ (by positivity) hpos]
    nlinarith
  have h7 : 5 / x₀ ≤ 1 / (4 * x₀ ^ 2) * (a₀ * x₀) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hxpos (by positivity)]
    nlinarith [sq_nonneg x₀, mul_pos hxpos hxpos]
  calc 5 / x₀ ≤ 1 / (4 * x₀ ^ 2) * (a₀ * x₀) := h7
    _ ≤ ‖z - z'‖ / (‖z‖ * ‖z'‖) * (a₀ * x₀) :=
        mul_le_mul_of_nonneg_right h6 (by positivity)

theorem near_zero_alg {k d : ℕ} {Q A : Fin (k + 1) → ℂ[X]} {u w E Fz : ℂ} {δ : ℝ}
    (hid : ∀ u Y : ℂ, u ≠ 0 →
      u ^ (d + k) * ∑ b : Fin (k + 1),
          (A b).eval u⁻¹ * (u⁻¹ * ((1 - u) / 2 + Y / Complex.exp 1)) ^ (b : ℕ) =
        ∑ j : Fin (k + 1), (Q j).eval u * Y ^ (j : ℕ))
    (hu0 : u ≠ 0) (hu : ‖u‖ ≤ 2) (hE : Real.exp (-2) ≤ ‖E‖) (hδ0 : 0 ≤ δ)
    (hδ : 2 * Real.exp 3 * δ ≤ 1)
    (hF : Fz = u⁻¹ * ((1 - u) / 2 + E / Complex.exp 1)) (hw : ‖Fz - w‖ ≤ δ)
    (hz : ∑ b : Fin (k + 1), (A b).eval u⁻¹ * w ^ (b : ℕ) = 0) :
    ‖∑ j : Fin (k + 1), (Q j).eval u * E ^ (j : ℕ)‖ ≤
      ∑ j : Fin (k + 1), ‖(Q j).eval u * E ^ (j : ℕ)‖ * (3 ^ (j : ℕ) * (2 * Real.exp 3 * δ)) := by
  have he0 : Complex.exp 1 ≠ 0 := Complex.exp_ne_zero 1
  have hEpos : 0 < ‖E‖ := lt_of_lt_of_le (Real.exp_pos _) hE
  have hE0 : E ≠ 0 := norm_pos_iff.1 hEpos
  set c : ℂ := (1 - u) / 2 with hc
  set Y : ℂ := Complex.exp 1 * (u * w - c) with hY
  have hw' : w = u⁻¹ * (c + Y / Complex.exp 1) := by
    rw [hY]; field_simp; ring
  have h1 : ∑ j : Fin (k + 1), (Q j).eval u * Y ^ (j : ℕ) = 0 := by
    rw [← hid u Y hu0, ← hw', hz, mul_zero]
  have h2 : E - Y = Complex.exp 1 * u * (Fz - w) := by
    rw [hF, hY]
    field_simp
    ring
  have hen : ‖Complex.exp 1‖ = Real.exp 1 := by
    rw [Complex.norm_exp]; simp
  have h3 : ‖E - Y‖ ≤ 2 * Real.exp 1 * δ := by
    rw [h2, norm_mul, norm_mul, hen]
    calc Real.exp 1 * ‖u‖ * ‖Fz - w‖ ≤ Real.exp 1 * 2 * δ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu (Real.exp_pos 1).le) hw (norm_nonneg _)
            (by positivity)
      _ = 2 * Real.exp 1 * δ := by ring
  set y : ℂ := Y / E with hy
  have h4 : ‖1 - y‖ ≤ 2 * Real.exp 3 * δ := by
    have : 1 - y = (E - Y) / E := by rw [hy]; field_simp
    rw [this, norm_div, div_le_iff₀ hEpos]
    have h5 : Real.exp 1 * Real.exp 2 = Real.exp 3 := by rw [← Real.exp_add]; norm_num
    have h6 : 1 ≤ ‖E‖ * Real.exp 2 := by
      calc (1 : ℝ) = Real.exp (-2) * Real.exp 2 := by rw [← Real.exp_add]; simp
        _ ≤ ‖E‖ * Real.exp 2 := mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le
    calc ‖E - Y‖ ≤ 2 * Real.exp 1 * δ := h3
      _ ≤ 2 * Real.exp 1 * δ * (‖E‖ * Real.exp 2) := by
          have : 0 ≤ 2 * Real.exp 1 * δ := by positivity
          nlinarith
      _ = 2 * Real.exp 3 * δ * ‖E‖ := by rw [← h5]; ring
  have hy2 : ‖y‖ ≤ 2 := by
    have : ‖y‖ ≤ ‖(1 : ℂ)‖ + ‖1 - y‖ := by
      calc ‖y‖ = ‖(1 : ℂ) - (1 - y)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    simp only [norm_one] at this
    linarith
  have h7 : ∀ j : ℕ, ‖1 - y ^ j‖ ≤ 3 ^ j * (2 * Real.exp 3 * δ) := by
    intro j
    have hg : 1 - y ^ j = (1 - y) * ∑ i ∈ Finset.range j, y ^ i := (mul_neg_geom_sum y j).symm
    rw [hg, norm_mul]
    have hs : ‖∑ i ∈ Finset.range j, y ^ i‖ ≤ 3 ^ j := by
      calc ‖∑ i ∈ Finset.range j, y ^ i‖ ≤ ∑ i ∈ Finset.range j, ‖y ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range j, (2 : ℝ) ^ i := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) hy2 i
        _ = 2 ^ j - 1 := by
            rw [geom_sum_eq (by norm_num)]; norm_num
        _ ≤ 3 ^ j := by
            have : (2 : ℝ) ^ j ≤ 3 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
            linarith
    calc ‖1 - y‖ * ‖∑ i ∈ Finset.range j, y ^ i‖ ≤ (2 * Real.exp 3 * δ) * 3 ^ j :=
          mul_le_mul h4 hs (norm_nonneg _) (by positivity)
      _ = 3 ^ j * (2 * Real.exp 3 * δ) := by ring
  have h8 : ∑ j : Fin (k + 1), (Q j).eval u * E ^ (j : ℕ) =
      ∑ j : Fin (k + 1), (Q j).eval u * E ^ (j : ℕ) * (1 - y ^ (j : ℕ)) := by
    have h9 : ∀ j : Fin (k + 1), (Q j).eval u * E ^ (j : ℕ) * (1 - y ^ (j : ℕ)) =
        (Q j).eval u * E ^ (j : ℕ) - (Q j).eval u * Y ^ (j : ℕ) := by
      intro j
      have : Y = y * E := by rw [hy]; field_simp
      rw [this, mul_pow]; ring
    rw [Finset.sum_congr rfl (fun j _ => h9 j), Finset.sum_sub_distrib, h1, sub_zero]
  rw [h8]
  calc _ ≤ ∑ j : Fin (k + 1), ‖(Q j).eval u * E ^ (j : ℕ) * (1 - y ^ (j : ℕ))‖ :=
        norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (h7 j) (norm_nonneg _)

end Singmaster.SqrtLog
