/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.ZeroEstimate.Defs

/-!
# Taylor truncation (W (6.4))

A function holomorphic on `closedBall 0 ρ` with `g 0 = 1` and `|g - 1| ≤ 1/10` is approximated on
`D(0, 5)` by a polynomial of degree `≤ J`, and `|e^z - 1| ≤ 1/10` for `|z| ≤ 0.09`.
-/

namespace Singmaster.SqrtLog

open Metric Polynomial

theorem taylorTrunc : TaylorTruncStatement := by
  intro g ρ J hρ hd hg0 hb
  have hρ0 : 0 < ρ := by linarith
  set h : ℂ → ℂ := fun s => g s - 1 with hh
  have hhd : DifferentiableOn ℂ h (closedBall 0 ρ) := hd.sub_const 1
  have hhball : DifferentiableOn ℂ h (ball 0 ρ) := hhd.mono ball_subset_closedBall
  have hdc : DiffContOnCl ℂ h (ball 0 ρ) :=
    ⟨hhball, hhd.continuousOn.mono closure_ball_subset_closedBall⟩
  set a : ℕ → ℂ := fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n h 0 with ha
  have hcauchy : ∀ n, ‖a n‖ ≤ (1 / 10) / ρ ^ n := by
    intro n
    have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := ρ)
      (C := 1 / 10) n hρ0 hdc (fun z hz => hb z (sphere_subset_closedBall hz))
    have hf : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
    rw [ha]
    simp only [norm_mul, norm_inv, Complex.norm_natCast]
    calc (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n h 0‖
        ≤ (n.factorial : ℝ)⁻¹ * (n.factorial * (1 / 10) / ρ ^ n) := by gcongr
      _ = (1 / 10) / ρ ^ n := by field_simp
  have h0 : h 0 = 0 := by simp [hh, hg0]
  have ha0 : a 0 = 0 := by simp [ha, h0]
  refine ⟨1 + ∑ i ∈ Finset.range (J + 1), Polynomial.C (a i) * X ^ i, ?_, ?_⟩
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
    have := Finset.mem_range.mp hi
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · intro s hs
    have hsρ : s ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff]; linarith
    have hsum : HasSum (fun n : ℕ => a n * s ^ n) (h s) := by
      have := Complex.hasSum_taylorSeries_on_ball hhball hsρ
      convert this using 2 with n
      simp [ha, smul_eq_mul]
      ring
    have hsplit := hsum.summable.sum_add_tsum_nat_add (J + 1)
    rw [hsum.tsum_eq] at hsplit
    have hrat : 5 / ρ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hρ0 (by norm_num)]; linarith
    have hr0 : 0 ≤ 5 / ρ := by positivity
    have hnorm : ‖s‖ / ρ ≤ 5 / ρ := by gcongr
    have hgeo : HasSum (fun i : ℕ => (1 / 10 : ℝ) * (5 / ρ) ^ (i + (J + 1)))
        ((1 / 10) * ((5 / ρ) ^ (J + 1) * (1 - 5 / ρ)⁻¹)) := by
      have := (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left
        ((1 / 10 : ℝ) * (5 / ρ) ^ (J + 1))
      convert this using 1
      · ext i; ring
      · ring
    have hbound : ‖∑' i : ℕ, a (i + (J + 1)) * s ^ (i + (J + 1))‖ ≤
        (1 / 10) * ((5 / ρ) ^ (J + 1) * (1 - 5 / ρ)⁻¹) := by
      refine tsum_of_norm_bounded hgeo (fun i => ?_)
      rw [norm_mul, norm_pow]
      have h1 := hcauchy (i + (J + 1))
      have h2 : ‖s‖ ^ (i + (J + 1)) ≤ 5 ^ (i + (J + 1)) := by gcongr
      calc ‖a (i + (J + 1))‖ * ‖s‖ ^ (i + (J + 1))
          ≤ ((1 / 10) / ρ ^ (i + (J + 1))) * 5 ^ (i + (J + 1)) := by gcongr
        _ = (1 / 10 : ℝ) * (5 / ρ) ^ (i + (J + 1)) := by
          rw [div_pow]; ring
    have hid : g s - (1 + ∑ i ∈ Finset.range (J + 1), Polynomial.C (a i) * X ^ i).eval s =
        ∑' i : ℕ, a (i + (J + 1)) * s ^ (i + (J + 1)) := by
      have : g s - 1 = h s := rfl
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← sub_sub, this, ← hsplit]
      ring
    rw [hid]
    refine hbound.trans ?_
    have hpos : 0 < (5 / ρ) ^ (J + 1) := by positivity
    have hinv : (1 - 5 / ρ)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc (1 / 10 : ℝ) * ((5 / ρ) ^ (J + 1) * (1 - 5 / ρ)⁻¹)
        ≤ (1 / 10) * ((5 / ρ) ^ (J + 1) * 2) := by gcongr
      _ = (1 / 5) * (5 / ρ) ^ (J + 1) := by ring

theorem expSubOne : ExpSubOneStatement := by
  intro z hz
  have h1 : ‖z‖ ≤ 1 := hz.trans (by norm_num)
  have h := Complex.exp_bound h1 (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one,
    Nat.factorial_two] at h
  have h2 : Complex.exp z - 1 = (Complex.exp z - (1 + z)) + z := by ring
  rw [h2]
  refine (norm_add_le _ _).trans ?_
  have h3 : ‖z‖ ^ 2 ≤ (9 / 100) ^ 2 := by gcongr
  have h4 : ‖Complex.exp z - (1 + z)‖ ≤ ‖z‖ ^ 2 * (3 / 4) := by
    refine h.trans (le_of_eq ?_)
    norm_num
  nlinarith [norm_nonneg z]

end Singmaster.SqrtLog
