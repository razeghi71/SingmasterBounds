/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.ZeroEstimate.Lemma51.Identity
import Singmaster.SqrtLog.ZeroEstimate.Defs

/-!
# Lemma 5.1: Taylor data of an exponential polynomial and Cauchy's estimates

For the exponential polynomial `G₀(s) = ∑_{j ≤ k} R_j(s) e^{jTs}` with poles `c_j = j T`, the
`i`-th derivative of `G₀` at `0` is the coefficient `y_i` of the partial-fraction identity
(`iteratedDeriv_expPolyG`), and Cauchy's estimate on `|s| = 1/2` gives `|y_i| ≤ i! 2^i m₀` when
`|G₀| ≤ m₀` on `|s| ≤ 1/2` (`yco_norm_le`).
-/

namespace Singmaster.SqrtLog.Lemma51

open Polynomial Metric

lemma iteratedDeriv_term (p n : ℕ) (a : ℂ) :
    iteratedDeriv n (fun s : ℂ => s ^ p * Complex.exp (a * s)) 0 =
      (n.descFactorial p : ℂ) * a ^ (n - p) := by
  rw [iteratedDeriv_fun_mul (by fun_prop) (by fun_prop)]
  simp only [iteratedDeriv_fun_pow_zero, iteratedDeriv_cexp_const_mul, mul_zero,
    Complex.exp_zero, mul_one]
  simp only [Nat.cast_ite, Nat.cast_zero, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  · have : n < p := by omega
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr this]; simp

/-- The pole `c_j = j T` of `Y`. -/
noncomputable def cpole (k : ℕ) (T : ℝ) (j : Fin (k + 1)) : ℂ := ((j : ℕ) : ℂ) * (T : ℂ)

section

variable {k : ℕ} {T : ℝ} {ν : Fin (k + 1) → ℕ} {R : Fin (k + 1) → ℂ[X]}

lemma eval_eq_sum_of_degree_lt {P : ℂ[X]} {n : ℕ} (h : P.degree < n) (s : ℂ) :
    P.eval s = ∑ p ∈ Finset.range n, P.coeff p * s ^ p := by
  by_cases hP : P = 0
  · simp [hP]
  · exact eval_eq_sum_range' (natDegree_lt_iff_degree_lt hP |>.mpr h) s

lemma expPolyG_eq (hdeg : ∀ j, (R j).degree < ν j) (s : ℂ) :
    expPolyG k T R s = ∑ j, ∑ p ∈ Finset.range (ν j),
      (R j).coeff p * (s ^ p * Complex.exp (cpole k T j * s)) := by
  unfold expPolyG
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [eval_eq_sum_of_degree_lt (hdeg j), Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  unfold cpole
  ring

lemma iteratedDeriv_expPolyG (hdeg : ∀ j, (R j).degree < ν j) (i : ℕ) :
    iteratedDeriv i (expPolyG k T R) 0 = yco (cpole k T) ν (fun j p => (R j).coeff p) i := by
  have hfun : expPolyG k T R = fun s => ∑ j, ∑ p ∈ Finset.range (ν j),
      (R j).coeff p * (s ^ p * Complex.exp (cpole k T j * s)) := funext (expPolyG_eq hdeg)
  rw [hfun, iteratedDeriv_fun_sum (fun j _ => by fun_prop)]
  unfold yco
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [iteratedDeriv_fun_sum (fun p _ => by fun_prop)]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_term]
  ring

lemma differentiable_expPolyG : Differentiable ℂ (expPolyG k T R) := by
  unfold expPolyG
  fun_prop

lemma yco_norm_le (m₀ : ℝ) (hdeg : ∀ j, (R j).degree < ν j)
    (hG : ∀ s : ℂ, ‖s‖ ≤ 1 / 2 → ‖expPolyG k T R s‖ ≤ m₀) (i : ℕ) :
    ‖yco (cpole k T) ν (fun j p => (R j).coeff p) i‖ ≤ i.factorial * 2 ^ i * m₀ := by
  rw [← iteratedDeriv_expPolyG hdeg]
  have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1 / 2)
    (C := m₀) (f := expPolyG k T R) i (by norm_num)
    (differentiable_expPolyG.differentiableOn.diffContOnCl)
    (fun z hz => hG z (by simpa using hz.le))
  refine this.trans (le_of_eq ?_)
  rw [div_pow, one_pow]
  field_simp

end

end Singmaster.SqrtLog.Lemma51
