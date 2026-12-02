/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Stirling.LogGamma

/-!
# `lg` interpolates `log m!`: W Lemma 2.1

From the functional equation `lg (z + 1) = lg z + Log (z + 1)` we get `lg m = lg 1 + log m!`, and
`lg 1 = 0` follows from Stirling's formula `Stirling.tendsto_stirlingSeq_sqrt_pi`, since
`|lg n - σ n| ≤ 1/n`.
-/

namespace Singmaster.SqrtLog

open Complex Filter Topology

theorem stirlingLg_nat {m : ℕ} (hm : 1 ≤ m) :
    stirlingLg (m : ℂ) = stirlingLg 1 + (Real.log (m.factorial) : ℂ) := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn' : 0 < n := hn
    have hz : 0 < (n : ℂ).re := by simpa using hn'
    have h := stirlingLg_succ hz
    rw [Nat.cast_succ, h, ih, Nat.factorial_succ, Nat.cast_mul, Real.log_mul
      (by positivity) (by positivity), Nat.cast_succ]
    push_cast
    rw [Complex.ofReal_log (by positivity)]
    push_cast
    ring

theorem stirlingSigma_nat (n : ℕ) :
    stirlingSigma (n : ℂ) =
      (((n : ℝ) + 1 / 2) * Real.log n - n + 1 / 2 * Real.log (2 * Real.pi) : ℝ) := by
  unfold stirlingSigma
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
  push_cast
  ring

/-- Stirling's formula in the form `σ n - log n! → 0`. -/
theorem stirling_sigma_sub_tendsto :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1 / 2) * Real.log n - n + 1 / 2 * Real.log (2 * Real.pi) -
      Real.log (n.factorial)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n)) atTop
      (𝓝 (Real.log (√Real.pi))) :=
    ((Real.continuousAt_log (by positivity)).tendsto).comp Stirling.tendsto_stirlingSeq_sqrt_pi
  have h0 := (tendsto_const_nhds (x := Real.log (√Real.pi))).sub hlim
  rw [sub_self] at h0
  refine h0.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hsq : 0 < √(2 * (n : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hpow : (0 : ℝ) < ((n : ℝ) / Real.exp 1) ^ n := by positivity
  unfold Stirling.stirlingSeq
  rw [Real.log_div hfac.ne' (by positivity), Real.log_mul hsq.ne' hpow.ne', Real.log_pow,
    Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_sqrt (x := 2 * (n : ℝ)) (by positivity), Real.log_sqrt Real.pi_pos.le,
    Real.log_mul (by norm_num) hn0.ne', Real.log_mul (by norm_num) Real.pi_pos.ne']
  ring

theorem stirlingLg_one : stirlingLg 1 = 0 := by
  have hA : Tendsto (fun n : ℕ => stirlingLg (n : ℂ) - stirlingSigma (n : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : 0 < n := hn
    have hz : 0 < (n : ℂ).re := by simpa using hn'
    have h1 : 1 ≤ ‖(n : ℂ)‖ := by simpa using hn
    simpa using stirlingLg_sub_le hz h1
  have hB : Tendsto (fun n : ℕ => stirlingSigma (n : ℂ) - (Real.log (n.factorial) : ℂ))
      atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp stirling_sigma_sub_tendsto
    simp only [Complex.ofReal_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, stirlingSigma_nat]
    push_cast
    ring
  have hsum := hA.add hB
  rw [add_zero] at hsum
  have hconst : Tendsto (fun _ : ℕ => stirlingLg 1) atTop (𝓝 0) := by
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [stirlingLg_nat hn]
    ring
  exact tendsto_nhds_unique tendsto_const_nhds hconst

/-- **W Lemma 2.1** (Stirling, via Binet / Gudermann). -/
theorem stirling : StirlingStatement :=
  ⟨stirlingLg, stirlingLg_differentiableOn,
    fun m hm => by rw [stirlingLg_nat hm, stirlingLg_one, zero_add],
    fun _ hz ha => stirlingLg_sub_le hz ha⟩

end Singmaster.SqrtLog
