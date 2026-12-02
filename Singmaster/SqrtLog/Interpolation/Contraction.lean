/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib

/-!
# Contraction estimate for the interpolating function

The real-analysis estimate behind the contraction estimate (3.5) of Proposition 3.1': with
`P j` bounded as in `hB1` (small `j`) and `hB2` (all `j`) and `Re G ≥ ℓ/19 + log ‖z‖ - 3/2`,
the weighted sum `∑_{j=1}^N 2j e^{2j} ‖P j e^{-2jG}/(2jz)‖` is at most `e^{-ℓ/20}`.

Every term is shown to be at most `e^{-ℓ/20} (1/2)^j`.
-/

namespace Singmaster.SqrtLog

open Real

lemma ic_exp_nat_ge (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h n
    _ = Real.exp n := by rw [← Real.exp_nat_mul]; simp

lemma ic_half (j : ℕ) : Real.exp (-(j : ℝ)) ≤ ((1 : ℝ) / 2) ^ j := by
  rw [Real.exp_neg, one_div, inv_pow]
  exact inv_anti₀ (by positivity) (ic_exp_nat_ge j)

lemma ic_geom (N : ℕ) : ∑ j ∈ Finset.Icc 1 N, ((1 : ℝ) / 2) ^ j ≤ 1 := by
  have h : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, ((1 : ℝ) / 2) ^ j = 1 - (1 / 2) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      ring
  rw [h]
  have : (0 : ℝ) < (1 / 2) ^ N := by positivity
  linarith

lemma ic_fin (A b y ℓ : ℝ) (j : ℕ) (hA : A ≤ Real.exp b) (h : b + y ≤ -ℓ / 20 - j) :
    A * Real.exp y ≤ Real.exp (-ℓ / 20) * ((1 : ℝ) / 2) ^ j := by
  calc A * Real.exp y ≤ Real.exp b * Real.exp y := by gcongr
    _ = Real.exp (b + y) := (Real.exp_add b y).symm
    _ ≤ Real.exp (-ℓ / 20 - j) := Real.exp_le_exp.mpr h
    _ = Real.exp (-ℓ / 20) * Real.exp (-(j : ℝ)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-ℓ / 20) * ((1 : ℝ) / 2) ^ j := by gcongr; exact ic_half j

lemma ic_big (x ℓ : ℝ) (hℓ : 3000 ≤ ℓ) (hx0 : 0 ≤ x) (hx : x ≤ Real.exp (ℓ / 100)) :
    x / 4 + 2 * ℓ ^ 2 + 2 ≤ Real.exp (ℓ / 40) := by
  have e8 : (256 : ℝ) ≤ Real.exp 8 := by
    have := ic_exp_nat_ge 8
    norm_num at this
    exact this
  have h1 : ℓ ≤ Real.exp (ℓ / 256 + 7) := by
    have a := Real.add_one_le_exp (ℓ / 256 - 1)
    have : Real.exp (ℓ / 256 + 7) = Real.exp 8 * Real.exp (ℓ / 256 - 1) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    have hp := Real.exp_pos (ℓ / 256 - 1)
    nlinarith
  have h2 : ℓ ^ 2 ≤ Real.exp (ℓ / 128 + 14) := by
    have : Real.exp (ℓ / 128 + 14) = Real.exp (ℓ / 256 + 7) * Real.exp (ℓ / 256 + 7) := by
      rw [← Real.exp_add]; ring_nf
    rw [this, sq]
    exact mul_self_le_mul_self (by linarith) h1
  have h3 : 12 * ℓ ^ 2 ≤ Real.exp (ℓ / 40) := by
    have a := Real.add_one_le_exp (ℓ / 40 - ℓ / 128 - 14)
    have : Real.exp (ℓ / 40) = Real.exp (ℓ / 128 + 14) * Real.exp (ℓ / 40 - ℓ / 128 - 14) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    have hp := Real.exp_pos (ℓ / 40 - ℓ / 128 - 14)
    have hq := Real.exp_pos (ℓ / 128 + 14)
    have : 12 ≤ Real.exp (ℓ / 40 - ℓ / 128 - 14) := by linarith
    calc 12 * ℓ ^ 2 ≤ Real.exp (ℓ / 128 + 14) * 12 := by linarith
      _ ≤ _ := by gcongr
  have h4 : 46 * x ≤ Real.exp (ℓ / 40) := by
    have a := Real.add_one_le_exp (3 * ℓ / 200)
    have : Real.exp (ℓ / 40) = Real.exp (ℓ / 100) * Real.exp (3 * ℓ / 200) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    have hp := Real.exp_pos (3 * ℓ / 200)
    have : 46 ≤ Real.exp (3 * ℓ / 200) := by linarith
    calc 46 * x ≤ x * Real.exp (3 * ℓ / 200) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_right hx hp.le
  have h5 : 1 + ℓ / 40 ≤ Real.exp (ℓ / 40) := Real.add_one_le_exp _ |>.trans' (by linarith)
  linarith

lemma ic_term_eq (j : ℕ) (hj : 1 ≤ j) (z G P : ℂ) (hz : z ≠ 0) :
    2 * (j : ℝ) * Real.exp (2 * j) *
        ‖P * Complex.exp (-(2 * (j : ℂ)) * G) / (2 * (j : ℂ) * z)‖
      = Real.exp (2 * j) * ‖P‖ * Real.exp (-(2 * j) * G.re) / ‖z‖ := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hn : ‖(2 * (j : ℂ))‖ = 2 * j := by
    rw [norm_mul]
    simp
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hre : (-(2 * (j : ℂ)) * G).re = -(2 * j) * G.re := by
    simp [Complex.mul_re]
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp, hre, hn]
  field_simp

lemma ic_range1 (j : ℕ) (hj : 1 ≤ j) (ℓ r Pn Gre : ℝ) (hr : 1 ≤ r)
    (hP : Pn ≤ 16 * r ^ (2 * j + 1)) (hG : ℓ / 19 + Real.log r - 3 / 2 ≤ Gre) :
    Real.exp (2 * j) * Pn * Real.exp (-(2 * j) * Gre) / r
      ≤ 16 * Real.exp (5 * j - 2 * j * ℓ / 19) := by
  have hr0 : 0 < r := by linarith
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hpow : r ^ (2 * j) = Real.exp (2 * j * Real.log r) := by
    have : Real.exp (((2 * j : ℕ) : ℝ) * Real.log r) = Real.exp (Real.log r) ^ (2 * j) :=
      Real.exp_nat_mul _ _
    rw [Real.exp_log hr0] at this
    push_cast at this
    exact this.symm
  have h1 : Real.exp (2 * j) * Pn * Real.exp (-(2 * j) * Gre) / r
      ≤ Real.exp (2 * j) * (16 * r ^ (2 * j + 1)) * Real.exp (-(2 * j) * Gre) / r := by
    gcongr
  have h2 : Real.exp (2 * j) * (16 * r ^ (2 * j + 1)) * Real.exp (-(2 * j) * Gre) / r
      = 16 * Real.exp (2 * j + 2 * j * Real.log r + -(2 * j) * Gre) := by
    rw [Real.exp_add, Real.exp_add, ← hpow, pow_succ]
    field_simp
  have h3 : 2 * j + 2 * j * Real.log r + -(2 * j) * Gre ≤ 5 * j - 2 * j * ℓ / 19 := by
    nlinarith [mul_le_mul_of_nonneg_left hG (by linarith : (0 : ℝ) ≤ 2 * j)]
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := by gcongr

lemma ic_range2 (j : ℕ) (hj : 1 ≤ j) (ℓ r Pn Gre : ℝ) (hr : 1 ≤ r) (hP0 : 0 ≤ Pn)
    (hP : Pn ≤ 8 * ((2 * j).factorial : ℝ) / (2 * Real.pi) ^ (2 * j + 1)
      * Real.exp (Real.pi * (r + 1)))
    (hπ : Real.pi * (r + 1) ≤ 64 * j) (hK : (2 * j : ℝ) ≤ Real.exp (ℓ / 40))
    (hG : ℓ / 19 + Real.log r - 3 / 2 ≤ Gre) :
    Real.exp (2 * j) * Pn * Real.exp (-(2 * j) * Gre) / r
      ≤ 8 * Real.exp (j * (ℓ / 20 + 69 - 2 * ℓ / 19)) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hr0 : 0 < r := by linarith
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr
  have hfac : ((2 * j).factorial : ℝ) ≤ (2 * j : ℝ) ^ (2 * j) := by
    have := Nat.factorial_le_pow (2 * j)
    exact_mod_cast this
  have hKp : (2 * j : ℝ) ^ (2 * j) ≤ Real.exp (2 * j * (ℓ / 40)) := by
    have h0 : (0 : ℝ) ≤ 2 * j := by linarith
    calc (2 * j : ℝ) ^ (2 * j) ≤ Real.exp (ℓ / 40) ^ (2 * j) := pow_le_pow_left₀ h0 hK _
      _ = Real.exp (((2 * j : ℕ) : ℝ) * (ℓ / 40)) := (Real.exp_nat_mul _ _).symm
      _ = _ := by push_cast; rfl
  have h2pi : (1 : ℝ) ≤ (2 * Real.pi) ^ (2 * j + 1) :=
    one_le_pow₀ (by linarith [Real.pi_gt_three])
  have hPb : Pn ≤ 8 * Real.exp (2 * j * (ℓ / 40) + 64 * j) := by
    have e1 : 8 * ((2 * j).factorial : ℝ) / (2 * Real.pi) ^ (2 * j + 1)
        ≤ 8 * Real.exp (2 * j * (ℓ / 40)) := by
      calc 8 * ((2 * j).factorial : ℝ) / (2 * Real.pi) ^ (2 * j + 1)
          ≤ 8 * ((2 * j).factorial : ℝ) := div_le_self (by positivity) h2pi
        _ ≤ _ := by gcongr; exact hfac.trans hKp
    calc Pn ≤ _ := hP
      _ ≤ 8 * Real.exp (2 * j * (ℓ / 40)) * Real.exp (64 * j) := by
          gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]
  have h1 : Real.exp (2 * j) * Pn * Real.exp (-(2 * j) * Gre) / r
      ≤ Real.exp (2 * j) * Pn * Real.exp (-(2 * j) * Gre) := by
    apply div_le_self (by positivity) hr
  have h2 : Real.exp (2 * j) * Pn * Real.exp (-(2 * j) * Gre)
      ≤ 8 * Real.exp (2 * j + (2 * j * (ℓ / 40) + 64 * j) + -(2 * j) * Gre) := by
    rw [Real.exp_add, Real.exp_add]
    have := Real.exp_pos (2 * j)
    have := Real.exp_pos (-(2 * j) * Gre)
    calc Real.exp (2 * j) * Pn * Real.exp (-(2 * j) * Gre)
        ≤ Real.exp (2 * j) * (8 * Real.exp (2 * j * (ℓ / 40) + 64 * j))
          * Real.exp (-(2 * j) * Gre) := by gcongr
      _ = _ := by rw [Real.exp_add (2 * j * (ℓ / 40)) (64 * j)]; ring
  have h3 : 2 * j + (2 * j * (ℓ / 40) + 64 * j) + -(2 * j) * Gre
      ≤ j * (ℓ / 20 + 69 - 2 * ℓ / 19) := by
    nlinarith [mul_le_mul_of_nonneg_left hG (by linarith : (0 : ℝ) ≤ 2 * j)]
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ _ := by gcongr

theorem interp_contraction (x₀ : ℕ) (ℓ : ℝ) (z G : ℂ) (P : ℕ → ℂ)
    (hx : Real.exp 30 ≤ (x₀ : ℝ)) (hℓ : 100 * Real.log x₀ ≤ ℓ)
    (hz1 : (x₀ : ℝ) / 3 < z.re) (hz2 : ‖z‖ < 5 * (x₀ : ℝ) / 2)
    (hG : ℓ / 19 + Real.log ‖z‖ - 3 / 2 ≤ G.re)
    (hB1 : ∀ j : ℕ, 1 ≤ j → j ≤ x₀ / 8 → ‖P j‖ ≤ 16 * ‖z‖ ^ (2 * j + 1))
    (hB2 : ∀ j : ℕ, 1 ≤ j → ‖P j‖ ≤
      8 * ((2 * j).factorial : ℝ) / (2 * Real.pi) ^ (2 * j + 1) * Real.exp (Real.pi * (‖z‖ + 1))) :
    ∑ j ∈ Finset.Icc 1 (x₀ / 8 + ⌈ℓ ^ 2⌉₊),
      2 * (j : ℝ) * Real.exp (2 * j) *
        ‖P j * Complex.exp (-(2 * (j : ℂ)) * G) / (2 * (j : ℂ) * z)‖ ≤ Real.exp (-ℓ / 20) := by
  have hx0 : (31 : ℝ) ≤ x₀ := by
    have := Real.add_one_le_exp (30 : ℝ)
    linarith
  have hxpos : 0 < (x₀ : ℝ) := by linarith
  have hlog : 30 ≤ Real.log x₀ := by
    rw [Real.le_log_iff_exp_le hxpos]
    exact hx
  have hℓ3 : 3000 ≤ ℓ := by linarith
  have hxl : (x₀ : ℝ) ≤ Real.exp (ℓ / 100) := by
    rw [← Real.log_le_iff_le_exp hxpos]
    linarith
  have hr1 : 1 ≤ ‖z‖ := by
    have := Complex.re_le_norm z
    linarith
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hr1
    linarith
  have hlogr : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hr1
  have hNle : ((x₀ / 8 + ⌈ℓ ^ 2⌉₊ : ℕ) : ℝ) ≤ (x₀ : ℝ) / 8 + ℓ ^ 2 + 1 := by
    have h1 : ((x₀ / 8 : ℕ) : ℝ) ≤ (x₀ : ℝ) / 8 := by
      have := Nat.cast_div_le (α := ℝ) (m := x₀) (n := 8)
      simpa using this
    have h2 : (⌈ℓ ^ 2⌉₊ : ℝ) < ℓ ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast
    linarith
  have hK : ∀ j ∈ Finset.Icc 1 (x₀ / 8 + ⌈ℓ ^ 2⌉₊), (2 * j : ℝ) ≤ Real.exp (ℓ / 40) := by
    intro j hj
    have hjN : j ≤ x₀ / 8 + ⌈ℓ ^ 2⌉₊ := (Finset.mem_Icc.mp hj).2
    have hjR : (j : ℝ) ≤ ((x₀ / 8 + ⌈ℓ ^ 2⌉₊ : ℕ) : ℝ) := by exact_mod_cast hjN
    have := ic_big x₀ ℓ hℓ3 hxpos.le hxl
    linarith
  have key : ∀ j ∈ Finset.Icc 1 (x₀ / 8 + ⌈ℓ ^ 2⌉₊),
      2 * (j : ℝ) * Real.exp (2 * j) *
        ‖P j * Complex.exp (-(2 * (j : ℂ)) * G) / (2 * (j : ℂ) * z)‖
        ≤ Real.exp (-ℓ / 20) * ((1 : ℝ) / 2) ^ j := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    rw [ic_term_eq j hj1 z G (P j) hz0]
    by_cases hjx : j ≤ x₀ / 8
    · have h := ic_range1 j hj1 ℓ ‖z‖ ‖P j‖ G.re hr1 (hB1 j hj1 hjx) hG
      refine h.trans (ic_fin 16 4 _ ℓ j ?_ ?_)
      · have := ic_exp_nat_ge 4
        norm_num at this
        exact this
      · nlinarith [mul_nonneg (sub_nonneg.mpr hj0) (by linarith : (0 : ℝ) ≤ 2 * ℓ / 19 - 6)]
    · have hjx' : (x₀ : ℝ) / 8 < j := by
        have h1 : x₀ < 8 * (x₀ / 8 + 1) := by omega
        have h2 : x₀ < 8 * j := by omega
        have h3 : (x₀ : ℝ) < 8 * j := by exact_mod_cast h2
        linarith
      have hπ : Real.pi * (‖z‖ + 1) ≤ 64 * j := by
        have := Real.pi_lt_d2
        nlinarith
      have h := ic_range2 j hj1 ℓ ‖z‖ ‖P j‖ G.re hr1 (norm_nonneg _) (hB2 j hj1) hπ
        (hK j hj) hG
      refine h.trans (ic_fin 8 3 _ ℓ j ?_ ?_)
      · have := ic_exp_nat_ge 3
        norm_num at this
        exact this
      · have hj3 : (3 : ℝ) ≤ j := by linarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hj3) (by linarith : (0 : ℝ) ≤ 21 * ℓ / 380 - 70)]
  calc _ ≤ ∑ j ∈ Finset.Icc 1 (x₀ / 8 + ⌈ℓ ^ 2⌉₊),
        Real.exp (-ℓ / 20) * ((1 : ℝ) / 2) ^ j := Finset.sum_le_sum key
    _ = Real.exp (-ℓ / 20) * ∑ j ∈ Finset.Icc 1 (x₀ / 8 + ⌈ℓ ^ 2⌉₊), ((1 : ℝ) / 2) ^ j := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-ℓ / 20) * 1 := by
        gcongr
        exact ic_geom _
    _ = _ := mul_one _

end Singmaster.SqrtLog
