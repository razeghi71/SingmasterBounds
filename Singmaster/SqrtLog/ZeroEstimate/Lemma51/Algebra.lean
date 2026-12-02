/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib

/-!
# Lemma 5.1: algebra of the characteristic polynomial

Coefficientwise ("Horner") expansion of the quotient of a polynomial by `(X - c)^(p+1)` in terms
of the iterated shifts `divX^[m]`, and coefficientwise domination of polynomials.
-/

namespace Singmaster.SqrtLog.Lemma51

open Polynomial

lemma coeff_iterate_divX {R : Type*} [Semiring R] (f : R[X]) (n l : ℕ) :
    (divX^[n] f).coeff l = f.coeff (l + n) := by
  induction n generalizing f l with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, coeff_divX]
    ring_nf

lemma coeff_mul_X_sub_C_succ (c : ℂ) (Q : ℂ[X]) (t : ℕ) :
    ((X - C c) * Q).coeff (t + 1) = Q.coeff t - c * Q.coeff (t + 1) := by
  simp [sub_mul, coeff_X_mul, coeff_C_mul]

lemma natDegree_pow_mul_le (c : ℂ) (p : ℕ) (Q : ℂ[X]) :
    ((X - C c) ^ p * Q).natDegree ≤ p + Q.natDegree := by
  refine natDegree_mul_le.trans (add_le_add ?_ le_rfl)
  exact natDegree_pow_le.trans (by simp)

lemma quot_coeff_zero (c : ℂ) (Q : ℂ[X]) (n : ℕ) (hn : Q.natDegree < n) (m : ℕ) :
    Q.coeff m = ∑ i ∈ Finset.range n, c ^ i * ((X - C c) * Q).coeff (m + i + 1) := by
  have key : ∀ n' : ℕ, Q.coeff m = ∑ i ∈ Finset.range n', c ^ i * ((X - C c) * Q).coeff (m + i + 1)
      + c ^ n' * Q.coeff (m + n') := by
    intro n'
    induction n' with
    | zero => simp
    | succ n' ih =>
      have hq := coeff_mul_X_sub_C_succ c Q (m + n')
      rw [show m + n' + 1 = m + (n' + 1) by ring] at hq
      rw [Finset.sum_range_succ]
      linear_combination ih - c ^ n' * hq
  rw [key n, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, add_zero]

lemma quot_coeff (c : ℂ) (p : ℕ) : ∀ (Q : ℂ[X]) (n : ℕ), Q.natDegree < n → ∀ m : ℕ,
    Q.coeff m = ∑ i ∈ Finset.range n, (((i + p).choose p : ℕ) : ℂ) * c ^ i *
      ((X - C c) ^ (p + 1) * Q).coeff (m + i + p + 1) := by
  induction p with
  | zero =>
    intro Q n hn m
    rw [quot_coeff_zero c Q n hn m]
    simp [pow_one]
  | succ p ih =>
    intro Q n hn m
    set χ' : ℂ[X] := (X - C c) ^ (p + 1) * Q with hχ'
    have hχ : (X - C c) ^ (p + 1 + 1) * Q = (X - C c) * χ' := by rw [hχ']; ring
    have hzero : χ'.coeff (m + n + p + 1) = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      have : χ'.natDegree ≤ p + 1 + Q.natDegree := natDegree_pow_mul_le c (p + 1) Q
      omega
    have hA : ∀ i, ((X - C c) ^ (p + 1 + 1) * Q).coeff (m + i + (p + 1) + 1) =
        χ'.coeff (m + i + p + 1) - c * χ'.coeff (m + i + p + 1 + 1) := by
      intro i
      rw [hχ, show m + i + (p + 1) + 1 = (m + i + p + 1) + 1 by ring]
      exact coeff_mul_X_sub_C_succ c χ' _
    simp_rw [hA]
    set f : ℕ → ℂ := fun i => (((i + p + 1).choose (p + 1) : ℕ) : ℂ) * c ^ i *
      χ'.coeff (m + i + p + 1) with hf
    set h : ℕ → ℂ := fun i => (((i + p).choose (p + 1) : ℕ) : ℂ) * c ^ i *
      χ'.coeff (m + i + p + 1) with hh
    set g : ℕ → ℂ := fun i => (((i + p).choose p : ℕ) : ℂ) * c ^ i *
      χ'.coeff (m + i + p + 1) with hg
    have h1 : ∀ i, (((i + (p + 1)).choose (p + 1) : ℕ) : ℂ) * c ^ i *
        (χ'.coeff (m + i + p + 1) - c * χ'.coeff (m + i + p + 1 + 1)) =
        f i - h (i + 1) := by
      intro i
      simp only [hf, hh]
      rw [show i + (p + 1) = i + p + 1 by ring, show i + 1 + p = i + p + 1 by ring,
        show m + (i + 1) + p + 1 = m + i + p + 1 + 1 by ring]
      ring
    have h2 : ∀ i, g i = f i - h i := by
      intro i
      simp only [hf, hh, hg]
      rw [Nat.choose_succ_succ (i + p) p]
      push_cast
      ring
    have hf0 : f n = 0 := by
      simp only [hf]
      rw [show m + n + p + 1 = m + n + p + 1 from rfl, hzero]
      simp
    have hh0 : h 0 = 0 := by simp [hh]
    have e1 : ∑ i ∈ Finset.range n, (f i - h (i + 1)) = ∑ i ∈ Finset.range (n + 1), g i := by
      rw [Finset.sum_sub_distrib, Finset.sum_congr rfl (fun i _ => h2 i),
        Finset.sum_sub_distrib, Finset.sum_range_succ f, hf0, add_zero,
        Finset.sum_range_succ' h, hh0, add_zero]
    have e2 : ∑ i ∈ Finset.range (n + 1), g i = ∑ i ∈ Finset.range n, g i := by
      rw [Finset.sum_range_succ, show g n = 0 by simp [hg, hzero], add_zero]
    simp_rw [h1]
    rw [e1, e2, ih Q n hn m]

end Singmaster.SqrtLog.Lemma51
