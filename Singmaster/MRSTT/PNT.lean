/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import PrimeNumberTheoremAnd.StrongPNT

/-!
# The prime number theorem with a power-of-log error term

MRSTT use "the prime number theorem with classical error term" in the proof of Proposition 1.12
(the case `F ≤ log^{CA} P`, and to count the primes in `[P, P + P log^{-100} P]`). This file
derives the needed form from `StrongPNT` of PrimeNumberTheoremAnd,
`ψ(x) - x = O(x exp(-c (log x)^{1/2}))`:

`abs_psi_sub_self_le`: for `A ≥ 0` there is `C` with `|ψ(x) - x| ≤ C x / (log x)^A` for all
`x ≥ 2`.
-/

namespace Singmaster

open Real Filter Asymptotics

/-- `exp(-c (log x)^{1/2}) = o((log x)^{-A})` for every `A`. -/
theorem exp_neg_sqrt_log_isLittleO {c : ℝ} (hc : 0 < c) (A : ℝ) :
    (fun x : ℝ => Real.exp (-c * Real.log x ^ (1 / 2 : ℝ))) =o[atTop]
      fun x => (Real.log x ^ A)⁻¹ := by
  have hv : Tendsto (fun x : ℝ => Real.log x ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_log_atTop
  have h0 : Tendsto (fun v : ℝ => v ^ (2 * A) / Real.exp (c * v)) atTop (nhds 0) :=
    (isLittleO_rpow_exp_pos_mul_atTop (2 * A) hc).tendsto_div_nhds_zero
  have h1 := h0.comp hv
  rw [isLittleO_iff_tendsto']
  · refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hlog : 0 < Real.log x := Real.log_pos hx
    simp only [Function.comp_apply, div_inv_eq_mul]
    rw [← Real.rpow_mul hlog.le, show (1 / 2 : ℝ) * (2 * A) = A by ring, div_eq_mul_inv,
      ← Real.exp_neg, neg_mul, mul_comm]
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx h
    have hlog : 0 < Real.log x := Real.log_pos hx
    exact absurd h (inv_ne_zero (Real.rpow_pos_of_pos hlog A).ne')

/-- **PNT with error `x / (log x)^A`**, valid for all `x ≥ 2`. -/
theorem abs_psi_sub_self_le {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ C * x / Real.log x ^ A := by
  obtain ⟨c, hc, hO⟩ := StrongPNT
  have hO' : (fun x : ℝ => Chebyshev.psi x - x) =O[atTop]
      fun x => x * (Real.log x ^ A)⁻¹ :=
    hO.trans ((isBigO_refl (fun x : ℝ => x) atTop).mul
      (exp_neg_sqrt_log_isLittleO hc A).isBigO)
  obtain ⟨C₀, hC₀⟩ := hO'.bound
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (hC₀.and (eventually_ge_atTop (2 : ℝ)))
  set K : ℝ := Real.log 4 + 4 with hK_def
  have hK : ∀ y : ℝ, 0 ≤ y → Chebyshev.psi y ≤ K * y := fun y hy =>
    Chebyshev.psi_le_const_mul_self hy
  -- Above `x₀` use the asymptotic bound; on `[2, x₀]` use `|ψ x - x| ≤ (K + 1) x`.
  refine ⟨max C₀ ((|K| + 1) * Real.log x₀ ^ A), fun x hx => ?_⟩
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hlog A
  have hx0 : 0 < x := by linarith
  rcases le_or_gt x₀ x with hxx | hxx
  · have h := (hx₀ x hxx).1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hx0,
      abs_of_pos hlogA] at h
    calc |Chebyshev.psi x - x| ≤ C₀ * (x * (Real.log x ^ A)⁻¹) := h
      _ = C₀ * x / Real.log x ^ A := by ring
      _ ≤ max C₀ ((|K| + 1) * Real.log x₀ ^ A) * x / Real.log x ^ A := by
          gcongr; exact le_max_left _ _
  · have hpsi0 : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
    have hpsi : Chebyshev.psi x ≤ |K| * x := (hK x hx0.le).trans (by gcongr; exact le_abs_self K)
    have hlogle : Real.log x ^ A ≤ Real.log x₀ ^ A :=
      Real.rpow_le_rpow hlog.le (Real.log_le_log hx0 hxx.le) hA
    calc |Chebyshev.psi x - x| ≤ (|K| + 1) * x := by
          rw [abs_le]; constructor <;> nlinarith [abs_nonneg K]
      _ = (|K| + 1) * x * Real.log x ^ A / Real.log x ^ A := by field_simp
      _ ≤ (|K| + 1) * x * Real.log x₀ ^ A / Real.log x ^ A := by gcongr
      _ = (|K| + 1) * Real.log x₀ ^ A * x / Real.log x ^ A := by ring
      _ ≤ max C₀ ((|K| + 1) * Real.log x₀ ^ A) * x / Real.log x ^ A := by
          gcongr; exact le_max_right _ _

end Singmaster
