/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Interpolation.Approximation

/-!
# Proposition 3.1': `InterpolatingStatement` from `StirlingStatement`

W Proposition 3.1 with the long truncation. With `lg` from the Stirling statement,
`N = ⌊x₀/8⌋ + ⌈ℓ²⌉`, `q = e^{-ℓ/20}` and `K = 100 N` iterations of `Φ_z`, put
`F = (z - 1)/2 + e^{g + v_K}` and `κ(u) = μ(u) + v_K(1/u)`. Then (a')–(d) of
`InterpolatingStatement` hold:

* holomorphy: `Interpolation.Holomorphy`, `Interpolation.Properties`;
* the contraction estimate `∑ 2j e^{2j} |a_j| ≤ q` on `Ω`: `Interpolation.ContractionOnOmega`
  (from `Interpolation.Bernoulli`, `Interpolation.Contraction`, `Interpolation.Binet`);
* (b), (c), (d): `Interpolation.Properties`; (a'): `Interpolation.Approximation` (from
  `Interpolation.LogIdentity`, `Interpolation.Numeric`).
-/

namespace Singmaster.SqrtLog

open Metric

/-- **Proposition 3.1'**, from W Lemma 2.1 (`StirlingStatement`). -/
theorem interpolating_of_stirling : StirlingStatement → InterpolatingStatement := by
  rintro ⟨lg, hd, hval, hlg⟩ t x₀ ht hx hℓ
  have hx1000 : (1000 : ℝ) ≤ x₀ := interp_exp30_ge.trans hx
  have hx0 : (0 : ℝ) < x₀ := by linarith
  have hlogx : (30 : ℝ) ≤ Real.log x₀ := by
    rw [Real.le_log_iff_exp_le hx0]; exact hx
  set L : ℝ := Real.log t with hLdef
  set ℓ : ℝ := L / x₀ with hℓdef
  have hL : L = ℓ * x₀ := by rw [hℓdef]; field_simp
  have hℓ0 : 0 ≤ ℓ := by linarith
  set N : ℕ := x₀ / 8 + ⌈ℓ ^ 2⌉₊ with hN
  have hq : ∀ z ∈ interpOmega x₀, ∑ j ∈ Finset.Icc 1 N,
      2 * (j : ℝ) * Real.exp (2 * j) * ‖interpA L lg j z‖ ≤ Real.exp (-ℓ / 20) := fun z hz =>
    interp_sum_le hlg hx hℓ hL hz
  have hqx : Real.exp (-ℓ / 20) ≤ 1 / (x₀ : ℝ) := interp_q_le hx1000 hℓ
  have hq4 : Real.exp (-ℓ / 20) ≤ 1 / 4 := by
    refine hqx.trans ?_
    rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
  have hK : 1 ≤ 100 * N := by
    have : 1 ≤ x₀ / 8 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      have : 1000 ≤ x₀ := by exact_mod_cast hx1000
      omega
    omega
  refine ⟨interpF L lg N (100 * N), interpKappa L lg N (100 * N), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨interpOmega x₀, isOpen_interpOmega x₀, interp_closedBall_subset (by linarith),
      differentiableOn_interpF hd⟩
  · exact ⟨interpOmegaInv x₀, isOpen_interpOmegaInv x₀,
      fun u hu => interp_inv_mem_omega (by linarith) hu, differentiableOn_interpKappa hd⟩
  · intro n m hnm h2 hm
    exact interp_approx hlg hval hx hℓ hL hN rfl hnm h2 hm
  · intro z hz
    exact interpF_norm_le hlg hx1000 hℓ0 hL hq hq4 hK hz
  · intro u hu _
    exact interpF_inv_eq (interp_inv_mem_omega (by linarith) hu).1
  · intro u hu
    exact interpKappa_sub_le hlg hx hq hq4 hqx hK hu
  · exact interpKappa_center_le hlg hx hq hq4 hK

end Singmaster.SqrtLog
