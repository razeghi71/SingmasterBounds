/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Statements

/-!
# Divisibility of the interpolation determinants by `G`

For integers `x_i`, `n_i` the determinant `det [x_i^a n_i^b]` is divisible by
`G = (∏_{a ≤ d} a!)^{k+1}`.  Proof: right multiplication by the unitriangular integer matrix
of coefficients of the falling factorials turns `x^a` into `a! · C(x, a)`.
-/

namespace Singmaster.SqrtLog

open Matrix Polynomial Kronecker

/-- Coefficient matrix of the falling factorials. -/
noncomputable def curveA_u (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  Matrix.of fun a' a => (descPochhammer ℤ (a : ℕ)).coeff (a' : ℕ)

theorem curveA_det_u (d : ℕ) : (curveA_u d).det = 1 := by
  have hup : (curveA_u d).BlockTriangular id := by
    intro a a' h
    simp only [curveA_u, Matrix.of_apply]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [descPochhammer_natDegree]
    exact h
  rw [Matrix.det_of_isUpperTriangular hup]
  apply Finset.prod_eq_one
  intro a _
  simp only [curveA_u, Matrix.of_apply]
  have := (monic_descPochhammer ℤ (a : ℕ)).coeff_natDegree
  rwa [descPochhammer_natDegree] at this

theorem curveA_eval (d : ℕ) (x : ℤ) (a : Fin (d + 1)) :
    ∑ a' : Fin (d + 1), x ^ (a' : ℕ) * curveA_u d a' a
      = ((a : ℕ).factorial : ℤ) * Ring.choose x (a : ℕ) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose x (a : ℕ)
  rw [← nsmul_eq_mul, ← h1, ← Polynomial.eval_eq_smeval,
    Polynomial.eval_eq_sum_range' (n := d + 1)]
  · rw [Finset.sum_range (fun i => (descPochhammer ℤ (a : ℕ)).coeff i * x ^ i)]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [curveA_u, Matrix.of_apply]
    ring
  · rw [descPochhammer_natDegree]
    exact a.2

theorem curveA_int (k d : ℕ) (x n : Fin (k + 1) × Fin (d + 1) → ℤ) :
    ∃ z : ℤ, (Matrix.of fun (i : Fin (k + 1) × Fin (d + 1)) (j : Fin (k + 1) × Fin (d + 1)) =>
      x i ^ (j.2 : ℕ) * n i ^ (j.1 : ℕ)).det = (curveG k d : ℤ) * z := by
  set X : Matrix (Fin (k + 1) × Fin (d + 1)) (Fin (k + 1) × Fin (d + 1)) ℤ :=
    Matrix.of fun i j => x i ^ (j.2 : ℕ) * n i ^ (j.1 : ℕ) with hX
  set U : Matrix (Fin (k + 1) × Fin (d + 1)) (Fin (k + 1) × Fin (d + 1)) ℤ :=
    (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ) ⊗ₖ curveA_u d with hU
  set C : Matrix (Fin (k + 1) × Fin (d + 1)) (Fin (k + 1) × Fin (d + 1)) ℤ :=
    Matrix.of fun i j => n i ^ (j.1 : ℕ) * Ring.choose (x i) (j.2 : ℕ) with hC
  have hdetU : U.det = 1 := by
    rw [hU, Matrix.det_kronecker, curveA_det_u]
    simp
  have hXU : X * U = C * Matrix.diagonal fun j => (((j.2 : ℕ).factorial : ℕ) : ℤ) := by
    ext i ⟨b, a⟩
    rw [Matrix.mul_diagonal]
    simp only [hX, hU, hC, Matrix.mul_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    have : ∀ b' : Fin (k + 1), ∀ a' : Fin (d + 1),
        x i ^ (a' : ℕ) * n i ^ (b' : ℕ) * ((if b' = b then (1 : ℤ) else 0) * curveA_u d a' a)
        = if b' = b then n i ^ (b : ℕ) * (x i ^ (a' : ℕ) * curveA_u d a' a) else 0 := by
      intro b' a'
      by_cases h : b' = b
      · subst h; simp; ring
      · simp [h]
    simp only [this]
    rw [Finset.sum_eq_single b (fun b' _ hb' => by simp [hb']) (by simp)]
    simp only [ite_true]
    rw [← Finset.mul_sum, curveA_eval]
    ring
  have hdet : X.det = C.det * ∏ j : Fin (k + 1) × Fin (d + 1), (((j.2 : ℕ).factorial : ℕ) : ℤ) := by
    have := congrArg Matrix.det hXU
    rw [Matrix.det_mul, Matrix.det_mul, hdetU, Matrix.det_diagonal] at this
    simpa using this
  refine ⟨C.det, ?_⟩
  rw [hdet, mul_comm]
  congr 1
  rw [Fintype.prod_prod_type]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, curveG]
  push_cast
  rw [Fin.prod_univ_eq_prod_range (fun a => ((a.factorial : ℕ) : ℤ)) (d + 1)]

/-- `G = (∏_{a ≤ d} a!)^{k+1}` divides `det [(m_i - x₀)^a n_i^b]` for natural numbers `m_i`,
`n_i`. -/
theorem curveG_dvd_det (k d x₀ : ℕ) (n m : Fin (k + 1) × Fin (d + 1) → ℕ) :
    ∃ z : ℤ, (Matrix.of fun (i : Fin (k + 1) × Fin (d + 1)) (j : Fin (k + 1) × Fin (d + 1)) =>
      (((m i : ℂ) - x₀) ^ (j.2 : ℕ) * (n i : ℂ) ^ (j.1 : ℕ))).det = (curveG k d : ℂ) * z := by
  obtain ⟨z, hz⟩ := curveA_int k d (fun i => (m i : ℤ) - x₀) (fun i => (n i : ℤ))
  refine ⟨z, ?_⟩
  have := congrArg (Int.castRingHom ℂ) hz
  rw [RingHom.map_det] at this
  convert this using 2
  · ext i j
    simp
  · simp

end Singmaster.SqrtLog
