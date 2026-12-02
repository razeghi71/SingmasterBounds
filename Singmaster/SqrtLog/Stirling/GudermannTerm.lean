/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib

/-!
# The Gudermann term `j` of Stirling's formula

For `Re w > 0` put `j(w) = (w + 1/2) (Log (w + 1) - Log w) - 1`. This is the summand of
the Gudermann series for `log Γ(z + 1) - σ(z)` (W §9). We prove `|j(w)| ≤ 1 / (8 |w|²)`
for `Re w > 0` and `|w| ≥ 1`, through the series
`j(w) = ∑_{k ≥ 1} t^{2k} / (2k + 1)` with `t = 1 / (2w + 1)`.
-/

namespace Singmaster.SqrtLog

open Complex

/-- `j(w) = (w + 1/2) (Log (w + 1) - Log w) - 1`. -/
noncomputable def stirlingJ (w : ℂ) : ℂ :=
  (w + 1 / 2) * (Complex.log (w + 1) - Complex.log w) - 1

theorem stirling_norm_sq (w : ℂ) : ‖2 * w + 1‖ ^ 2 = 4 * ‖w‖ ^ 2 + 4 * w.re + 1 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring

/-- `Log a - Log b = Log (a / b)` when both have positive real part. -/
theorem stirling_log_sub_log {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Complex.log a - Complex.log b = Complex.log (a / b) := by
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hb0 : b ≠ 0 := fun h => by simp [h] at hb
  have haa := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ha)
  have hbb := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hb)
  have hbpi : b.arg ≠ Real.pi := by
    intro h
    rw [h, abs_of_pos Real.pi_pos] at hbb
    linarith [Real.pi_pos]
  have hinv : b⁻¹.arg = -b.arg := by
    rw [Complex.arg_inv, ite_eq_right hbpi]
  rw [abs_lt] at haa hbb
  rw [div_eq_mul_inv, (Complex.log_mul_eq_add_log_iff ha0 (inv_ne_zero hb0)).2 ?_,
    Complex.log_inv b hbpi, sub_eq_add_neg]
  rw [hinv]
  constructor <;> linarith [Real.pi_pos]

/-- The series of `j` in `t = 1 / (2 w + 1)`. -/
theorem stirlingJ_hasSum {w : ℂ} (hw : 0 < w.re) :
    HasSum (fun n : ℕ => ((2 * w + 1)⁻¹) ^ (2 * n + 2) / (2 * n + 3)) (stirlingJ w) := by
  set t : ℂ := (2 * w + 1)⁻¹ with ht
  have hn : 1 < ‖2 * w + 1‖ := by
    have h := stirling_norm_sq w
    nlinarith [norm_nonneg w, norm_nonneg (2 * w + 1), sq_nonneg ‖w‖]
  have h2w : (2 * w + 1) ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact absurd hn (by norm_num)
  have htn : ‖t‖ < 1 := by
    rw [ht, norm_inv]
    exact inv_lt_one_of_one_lt₀ hn
  have ht0 : t ≠ 0 := inv_ne_zero h2w
  have htm : t * (2 * w + 1) = 1 := inv_mul_cancel₀ h2w
  -- the series of `Log (1 + t) - Log (1 - t)`
  have hs := (Complex.hasSum_taylorSeries_log htn).add (Complex.hasSum_taylorSeries_neg_log htn)
  have hodd : HasSum (fun n : ℕ => 2 * t ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℂ))
      (Complex.log (1 + t) - Complex.log (1 - t)) := by
    have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) := fun a b h => by simpa using h
    have hz : ∀ k ∉ Set.range (fun n : ℕ => 2 * n + 1),
        (fun k : ℕ => (-1) ^ (k + 1) * t ^ k / k + t ^ k / k) k = 0 := by
      intro k hk
      have hke : Even k := by
        rcases Nat.even_or_odd k with h | ⟨m, hm⟩
        · exact h
        · exact absurd ⟨m, hm.symm⟩ hk
      simp only [hke.add_one.neg_one_pow]
      ring
    have h := (hinj.hasSum_iff hz).2 hs
    rw [sub_eq_add_neg]
    convert h using 1
    ext n
    simp only [Function.comp]
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, pow_mul, neg_one_sq, one_pow, one_mul]
    ring
  have hlog : Complex.log (w + 1) - Complex.log w =
      Complex.log (1 + t) - Complex.log (1 - t) := by
    have hre : ∀ s : ℂ, ‖s‖ < 1 → 0 < (1 + s).re := fun s hs => by
      have := Complex.abs_re_le_norm s
      rw [abs_le] at this
      simp
      linarith
    rw [stirling_log_sub_log (by simpa using hw.trans (lt_add_one _)) hw,
      stirling_log_sub_log (hre t htn)
        (by simpa [sub_eq_add_neg] using hre (-t) (by simpa using htn))]
    congr 1
    have e1 : 1 + t = 2 * (w + 1) * t := by linear_combination (-1 : ℂ) * htm
    have e2 : 1 - t = 2 * w * t := by linear_combination (-1 : ℂ) * htm
    have hw0 : w ≠ 0 := fun h => by simp [h] at hw
    rw [e1, e2]
    field_simp
  have hf' : HasSum (fun n : ℕ => t ^ (2 * n) / (2 * n + 1))
      ((2 * t)⁻¹ * (Complex.log (1 + t) - Complex.log (1 - t))) := by
    convert hodd.mul_left ((2 * t)⁻¹) using 1
    ext n
    push_cast
    field_simp
    ring
  have hf'' := (hasSum_nat_add_iff' 1).2 hf'
  convert hf'' using 1
  · ext n
    push_cast
    ring_nf
  · have hwt : w + 1 / 2 = (2 * t)⁻¹ := by
      rw [mul_inv, ht, inv_inv]
      ring
    simp only [stirlingJ, hlog, hwt]
    simp

/-- `|j(w)| ≤ 1 / (12 |w|²)` for `Re w > 0` (the sharp constant). -/
theorem stirlingJ_norm_le {w : ℂ} (hw : 0 < w.re) : ‖stirlingJ w‖ ≤ 1 / (12 * ‖w‖ ^ 2) := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have hwpos : 0 < ‖w‖ ^ 2 := by positivity
  set N : ℝ := ‖2 * w + 1‖ ^ 2 with hN
  have hN1 : 4 * ‖w‖ ^ 2 + 1 ≤ N := by rw [hN, stirling_norm_sq]; linarith
  have hNpos : 0 < N := by linarith
  have hs : ‖((2 * w + 1)⁻¹)‖ ^ 2 = N⁻¹ := by rw [norm_inv, inv_pow]
  have hlt : N⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hg : HasSum (fun n : ℕ => (N⁻¹ / 3) * (N⁻¹) ^ n) ((N⁻¹ / 3) * (1 - N⁻¹)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hlt).mul_left _
  refine (stirlingJ_hasSum hw).norm_le_of_bounded hg (fun n => ?_) |>.trans ?_
  · rw [norm_div, norm_pow, pow_add, pow_mul, hs]
    have h3 : ‖(2 * n + 3 : ℂ)‖ = 2 * n + 3 := by
      have : (2 * n + 3 : ℂ) = ((2 * n + 3 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [h3]
    have : (0 : ℝ) < N⁻¹ ^ n := by positivity
    rw [div_le_iff₀ (by positivity)]
    have hp : 0 < N⁻¹ * N⁻¹ ^ n := by positivity
    nlinarith [mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) n)]
  · have hN1' : 0 < N - 1 := by linarith
    have : N⁻¹ / 3 * (1 - N⁻¹)⁻¹ = 1 / (3 * (N - 1)) := by
      have : N ≠ 0 := hNpos.ne'
      have : N - 1 ≠ 0 := hN1'.ne'
      field_simp
    rw [this]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

end Singmaster.SqrtLog
