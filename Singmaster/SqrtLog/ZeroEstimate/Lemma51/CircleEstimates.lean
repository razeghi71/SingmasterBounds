/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.ZeroEstimate.Lemma51.CauchyIntegral
import Singmaster.SqrtLog.ZeroEstimate.Lemma51.Domination

/-!
# Lemma 5.1: estimates for `Y` on a circle

`Y_norm_le`: on a circle where `χ` does not vanish, `|Y(z)|` is bounded through
`χ(z) Y(z) = ∑_{t < ν} y_t χ_t(z)`, the domination of `χ_t` and `|y_t| ≤ t! 2^t m₀`.
`circ_bound`: the resulting bound for the sum of the pole contributions inside the circle
(`circle_rep`).
-/

namespace Singmaster.SqrtLog.Lemma51

open Polynomial Metric

lemma sum_fact_pow_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ t ∈ Finset.range n, (t.factorial : ℝ) * x ^ t ≤ n * max 1 (((n : ℝ) * x) ^ n) := by
  have : ∀ t ∈ Finset.range n, (t.factorial : ℝ) * x ^ t ≤ max 1 (((n : ℝ) * x) ^ n) := by
    intro t ht
    have htn : t ≤ n := (Finset.mem_range.mp ht).le
    have h1 : (t.factorial : ℝ) ≤ (n : ℝ) ^ t := by
      exact_mod_cast (Nat.factorial_le_pow t).trans (Nat.pow_le_pow_left htn t)
    calc (t.factorial : ℝ) * x ^ t ≤ (n : ℝ) ^ t * x ^ t := by gcongr
      _ = ((n : ℝ) * x) ^ t := (mul_pow _ _ _).symm
      _ ≤ max 1 (((n : ℝ) * x) ^ n) := by
        rcases le_total ((n : ℝ) * x) 1 with h | h
        · exact le_max_of_le_left (pow_le_one₀ (by positivity) h)
        · exact le_max_of_le_right (pow_le_pow_right₀ h htn)
  calc _ ≤ ∑ t ∈ Finset.range n, max 1 (((n : ℝ) * x) ^ n) := Finset.sum_le_sum this
    _ = _ := by simp

lemma Y_norm_le {ι : Type*} [Fintype ι] (c : ι → ℂ) (ν : ι → ℕ) (r : ι → ℕ → ℂ) (z : ℂ)
    (hz : z ≠ 0) (hχ : (chi c ν).eval z ≠ 0) (g : ℝ[X]) (hd : Dom (chi c ν) g) (E m : ℝ)
    (hE : g.eval ‖z‖ ≤ E * ‖(chi c ν).eval z‖)
    (hy : ∀ t, ‖yco c ν r t‖ ≤ t.factorial * 2 ^ t * m) :
    ‖Yfun c ν r z‖ ≤ E * m *
      ∑ t ∈ Finset.range (∑ h, ν h), (t.factorial : ℝ) * 2 ^ t / ‖z‖ ^ (t + 1) := by
  have hm : 0 ≤ m := by
    have := (norm_nonneg _).trans (hy 0)
    simpa using this
  have ha : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hχpos : 0 < ‖(chi c ν).eval z‖ := norm_pos_iff.mpr hχ
  have key := chi_Y c ν r z hχ
  have htail : ∀ t, ‖(chiTail (chi c ν) t).eval z‖ ≤
      E * ‖(chi c ν).eval z‖ / ‖z‖ ^ (t + 1) := by
    intro t
    have h1 := ((hd.divX_iter (t + 1)).eval z)
    have h2 := pow_mul_eval_divX_le (fun l => hd.nonneg l) (t + 1) ha.le
    refine h1.trans ?_
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h2.trans hE
  have hS : ‖∑ t ∈ Finset.range (∑ h, ν h), yco c ν r t * (chiTail (chi c ν) t).eval z‖ ≤
      (E * m * ∑ t ∈ Finset.range (∑ h, ν h), (t.factorial : ℝ) * 2 ^ t / ‖z‖ ^ (t + 1)) *
        ‖(chi c ν).eval z‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum (fun t _ => ?_)
    rw [norm_mul]
    calc ‖yco c ν r t‖ * ‖(chiTail (chi c ν) t).eval z‖
        ≤ (t.factorial * 2 ^ t * m) * (E * ‖(chi c ν).eval z‖ / ‖z‖ ^ (t + 1)) :=
          mul_le_mul (hy t) (htail t) (norm_nonneg _) (by positivity)
      _ = E * m * ((t.factorial : ℝ) * 2 ^ t / ‖z‖ ^ (t + 1)) * ‖(chi c ν).eval z‖ := by ring
  rw [← key, norm_mul] at hS
  exact le_of_mul_le_mul_right hS hχpos

lemma circ_bound {ι : Type*} [Fintype ι] (c : ι → ℂ) (ν : ι → ℕ) (r : ι → ℕ → ℂ) (c0 : ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) (hc : ∀ j, ‖c j - c0‖ ≠ ρ) (s : ℂ) (M B : ℝ)
    (hM : ∀ z ∈ sphere c0 ρ, ‖Yfun c ν r z‖ ≤ M)
    (hB : ∀ z ∈ sphere c0 ρ, ‖Complex.exp (s * z)‖ ≤ B) :
    ‖∑ j, if ‖c j - c0‖ < ρ then
        ∑ p ∈ Finset.range (ν j), r j p * (s ^ p * Complex.exp (s * c j)) else 0‖ ≤
      ρ * (M * B) := by
  rw [← circle_rep c ν r c0 ρ hρ hc s]
  have hM0 : 0 ≤ M := by
    have hz : c0 + (ρ : ℂ) ∈ sphere c0 ρ := by
      rw [mem_sphere, dist_eq_norm]
      simp [abs_of_pos hρ]
    exact (norm_nonneg _).trans (hM _ hz)
  refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hρ.le (fun z hz => ?_)
  rw [norm_mul]
  exact mul_le_mul (hM z hz) (hB z hz) (norm_nonneg _) hM0

end Singmaster.SqrtLog.Lemma51
