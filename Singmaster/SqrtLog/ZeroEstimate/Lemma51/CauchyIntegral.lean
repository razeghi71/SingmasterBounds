/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.ZeroEstimate.Lemma51.Identity

/-!
# Lemma 5.1: Cauchy integral representation of an exponential polynomial

`circle_rep`: for `Y(w) = ∑_{j,p} r_{jp} p! (w - c_j)^{-p-1}` and a circle `|w - c₀| = ρ` through
no pole, `(2πi)⁻¹ ∮ Y(w) e^{sw} dw` is the sum of `∑_p r_{jp} s^p e^{s c_j}` over the poles
`c_j` inside the circle. `circ_bound` (in `Lemma51.CircleEstimates`) turns this into a bound.
-/

namespace Singmaster.SqrtLog.Lemma51

open Polynomial Metric Complex

lemma sphere_ne_pole {w c0 z : ℂ} {ρ : ℝ} (hw : ‖w - c0‖ ≠ ρ) (hz : z ∈ sphere c0 ρ) :
    z - w ≠ 0 := by
  intro h
  have : z = w := sub_eq_zero.mp h
  apply hw
  rw [← this, ← dist_eq_norm]
  exact mem_sphere.mp hz

lemma circle_term (s w c0 : ℂ) (ρ : ℝ) (hρ : 0 < ρ) (hw : ‖w - c0‖ ≠ ρ) (p : ℕ) :
    (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(c0, ρ),
        ((p.factorial : ℂ) * ((z - w) ^ (p + 1))⁻¹ * Complex.exp (s * z)) =
      if ‖w - c0‖ < ρ then s ^ p * Complex.exp (s * w) else 0 := by
  have hpt : ∀ z : ℂ, ((p.factorial : ℂ) * ((z - w) ^ (p + 1))⁻¹ * Complex.exp (s * z)) =
      (p.factorial : ℂ) • ((1 / (z - w) ^ (p + 1)) • Complex.exp (s * z)) := by
    intro z
    simp only [smul_eq_mul, one_div]
    ring
  simp_rw [hpt]
  rw [circleIntegral.integral_smul]
  split_ifs with hin
  · have hentire : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (s * z)) (closedBall c0 ρ) :=
      (by fun_prop : Differentiable ℂ (fun z : ℂ => Complex.exp (s * z))).differentiableOn
    have hw' : w ∈ ball c0 ρ := by
      rw [mem_ball, dist_eq_norm]; exact hin
    rw [hentire.circleIntegral_one_div_sub_pow_smul p hw', iteratedDeriv_cexp_const_mul]
    simp only [smul_eq_mul]
    have hf : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
    field_simp [Real.pi_ne_zero]
  · have hout : ρ < ‖w - c0‖ := lt_of_le_of_ne (not_lt.mp hin) (Ne.symm hw)
    have hd : DifferentiableOn ℂ (fun z : ℂ => (1 / (z - w) ^ (p + 1)) • Complex.exp (s * z))
        (closedBall c0 ρ) := by
      intro z hz
      have hne : z - w ≠ 0 := by
        intro h
        have h1 : z = w := sub_eq_zero.mp h
        have h2 := mem_closedBall.mp hz
        rw [dist_eq_norm, h1] at h2
        linarith
      refine DifferentiableAt.differentiableWithinAt ?_
      have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 / (z - w) ^ (p + 1)) z := by
        have h : DifferentiableAt ℂ (fun z : ℂ => ((z - w) ^ (p + 1))⁻¹) z :=
          DifferentiableAt.inv (by fun_prop) (pow_ne_zero _ hne)
        simpa only [one_div] using h
      have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (s * z)) z := by fun_prop
      exact h1.smul h2
    rw [DiffContOnCl.circleIntegral_eq_zero hρ.le
      ((hd.mono closure_ball_subset_closedBall).diffContOnCl)]
    simp

/-- Cauchy representation: `(2πi)⁻¹ ∮ Y(z) e^{sz} dz` is the sum of the contributions of the poles
inside the circle. -/
lemma circle_rep {ι : Type*} [Fintype ι] (c : ι → ℂ) (ν : ι → ℕ) (r : ι → ℕ → ℂ) (c0 : ℂ)
    (ρ : ℝ) (hρ : 0 < ρ) (hc : ∀ j, ‖c j - c0‖ ≠ ρ) (s : ℂ) :
    (2 * Real.pi * I : ℂ)⁻¹ • ∮ z in C(c0, ρ), Yfun c ν r z * Complex.exp (s * z) =
      ∑ j, if ‖c j - c0‖ < ρ then
        ∑ p ∈ Finset.range (ν j), r j p * (s ^ p * Complex.exp (s * c j)) else 0 := by
  have hint : ∀ j p, CircleIntegrable (fun z : ℂ => r j p * ((p.factorial : ℂ) *
      ((z - c j) ^ (p + 1))⁻¹ * Complex.exp (s * z))) c0 ρ := by
    intro j p
    refine ContinuousOn.circleIntegrable hρ.le ?_
    have hA : ContinuousOn (fun z : ℂ => ((z - c j) ^ (p + 1))⁻¹) (sphere c0 ρ) := by
      have h : Continuous (fun z : ℂ => (z - c j) ^ (p + 1)) := by fun_prop
      exact h.continuousOn.inv₀ (fun z hz => pow_ne_zero _ (sphere_ne_pole (hc j) hz))
    have hB : ContinuousOn (fun z : ℂ => Complex.exp (s * z)) (sphere c0 ρ) := by fun_prop
    exact continuousOn_const.mul ((continuousOn_const.mul hA).mul hB)
  have hexp : ∀ z : ℂ, Yfun c ν r z * Complex.exp (s * z) =
      ∑ j, ∑ p ∈ Finset.range (ν j), r j p * ((p.factorial : ℂ) *
        ((z - c j) ^ (p + 1))⁻¹ * Complex.exp (s * z)) := by
    intro z
    unfold Yfun
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    ring
  simp_rw [hexp]
  have e1 : ∮ z in C(c0, ρ), ∑ j, ∑ p ∈ Finset.range (ν j), r j p * ((p.factorial : ℂ) *
        ((z - c j) ^ (p + 1))⁻¹ * Complex.exp (s * z)) =
      ∑ j, ∮ z in C(c0, ρ), ∑ p ∈ Finset.range (ν j), r j p * ((p.factorial : ℂ) *
        ((z - c j) ^ (p + 1))⁻¹ * Complex.exp (s * z)) :=
    circleIntegral.integral_fun_sum (fun j _ => by
      have h := CircleIntegrable.sum (Finset.range (ν j)) (fun p _ => hint j p)
      convert h using 1
      ext z
      simp [Finset.sum_apply])
  rw [e1, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have e2 : ∮ z in C(c0, ρ), ∑ p ∈ Finset.range (ν j), r j p * ((p.factorial : ℂ) *
        ((z - c j) ^ (p + 1))⁻¹ * Complex.exp (s * z)) =
      ∑ p ∈ Finset.range (ν j), ∮ z in C(c0, ρ), r j p * ((p.factorial : ℂ) *
        ((z - c j) ^ (p + 1))⁻¹ * Complex.exp (s * z)) :=
    circleIntegral.integral_fun_sum (fun p _ => hint j p)
  rw [e2, Finset.smul_sum]
  split_ifs with hin
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [circleIntegral.integral_const_mul, smul_eq_mul]
    have := circle_term s (c j) c0 ρ hρ (hc j) p
    rw [smul_eq_mul, ite_eq_left hin] at this
    rw [mul_left_comm, this]
  · refine Finset.sum_eq_zero (fun p _ => ?_)
    rw [circleIntegral.integral_const_mul, smul_eq_mul]
    have := circle_term s (c j) c0 ρ hρ (hc j) p
    rw [smul_eq_mul, ite_eq_right hin] at this
    rw [mul_left_comm, this, mul_zero]

end Singmaster.SqrtLog.Lemma51
