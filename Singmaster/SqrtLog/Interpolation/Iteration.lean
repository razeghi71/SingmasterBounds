/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Interpolation.Defs

/-!
# The contraction `Φ_z` and its iterates

For fixed `z`, put `Φ(w) = ∑_{j=1}^N a_j e^{-2jw}` with abstract coefficients `a_j`. If
`∑_{j ≤ N} 2j e^{2j} ‖a_j‖ ≤ q ≤ 1/4`, then `Φ` maps the closed unit disc into the disc of radius
`q`, is `q`-Lipschitz there, and the iterates `Φ^k(0)` converge geometrically to every
approximate fixed point (W (3.4) in a form that needs no limit).
-/

namespace Singmaster.SqrtLog

open Metric

/-- `∑_{j=1}^N a_j e^{-2jw}` with abstract coefficients. -/
noncomputable def iterPhi (a : ℕ → ℂ) (N : ℕ) (w : ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 N, a j * Complex.exp (-(2 * (j : ℂ)) * w)

/-- The iterates of `iterPhi a N` from `0`. -/
noncomputable def iterSeq (a : ℕ → ℂ) (N : ℕ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => iterPhi a N (iterSeq a N k)

theorem interpIter_eq_iterSeq (L : ℝ) (lg : ℂ → ℂ) (N : ℕ) (z : ℂ) (k : ℕ) :
    interpIter L lg N k z = iterSeq (fun j => interpA L lg j z) N k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [interpIter, iterSeq, ih]; rfl

theorem norm_exp_neg_two_mul_le {w : ℂ} (hw : ‖w‖ ≤ 1) (j : ℕ) :
    ‖Complex.exp (-(2 * (j : ℂ)) * w)‖ ≤ Real.exp (2 * j) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have h1 : (-(2 * (j : ℂ)) * w).re ≤ ‖-(2 * (j : ℂ)) * w‖ := Complex.re_le_norm _
  have h2 : ‖-(2 * (j : ℂ)) * w‖ ≤ 2 * j := by
    rw [norm_mul, norm_neg, norm_mul]
    simp only [Complex.norm_ofNat, Complex.norm_natCast]
    nlinarith [Nat.cast_nonneg (α := ℝ) j, norm_nonneg w]
  linarith

theorem norm_iterPhi_le {a : ℕ → ℂ} {N : ℕ} {q : ℝ}
    (hq : ∑ j ∈ Finset.Icc 1 N, 2 * (j : ℝ) * Real.exp (2 * j) * ‖a j‖ ≤ q)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖iterPhi a N w‖ ≤ q := by
  refine (norm_sum_le _ _).trans (le_trans ?_ hq)
  refine Finset.sum_le_sum fun j hj => ?_
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
  rw [norm_mul]
  have h := norm_exp_neg_two_mul_le hw j
  have hn := norm_nonneg (a j)
  calc ‖a j‖ * ‖Complex.exp (-(2 * (j : ℂ)) * w)‖ ≤ ‖a j‖ * Real.exp (2 * j) :=
        mul_le_mul_of_nonneg_left h hn
    _ ≤ 2 * (j : ℝ) * Real.exp (2 * j) * ‖a j‖ := by
        have := Real.exp_pos (2 * (j : ℝ))
        nlinarith [mul_nonneg hn this.le]

theorem hasDerivAt_iterPhi (a : ℕ → ℂ) (N : ℕ) (w : ℂ) :
    HasDerivAt (iterPhi a N)
      (∑ j ∈ Finset.Icc 1 N, a j * (Complex.exp (-(2 * (j : ℂ)) * w) * (-(2 * (j : ℂ))))) w := by
  unfold iterPhi
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h1 : HasDerivAt (fun w : ℂ => -(2 * (j : ℂ)) * w) (-(2 * (j : ℂ))) w := by
    simpa using (hasDerivAt_id w).const_mul (-(2 * (j : ℂ)))
  exact (h1.cexp).const_mul (a j)

theorem norm_iterPhi_sub_le {a : ℕ → ℂ} {N : ℕ} {q : ℝ}
    (hq : ∑ j ∈ Finset.Icc 1 N, 2 * (j : ℝ) * Real.exp (2 * j) * ‖a j‖ ≤ q)
    {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) :
    ‖iterPhi a N w - iterPhi a N w'‖ ≤ q * ‖w - w'‖ := by
  have hconv : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall _ _
  refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := iterPhi a N)
    (f' := fun w => ∑ j ∈ Finset.Icc 1 N,
      a j * (Complex.exp (-(2 * (j : ℂ)) * w) * (-(2 * (j : ℂ)))))
    (fun x _ => (hasDerivAt_iterPhi a N x).hasDerivWithinAt) ?_ hconv
    (by simpa using hw') (by simpa using hw)
  intro x hx
  have hx1 : ‖x‖ ≤ 1 := by simpa using hx
  refine (norm_sum_le _ _).trans (le_trans ?_ hq)
  refine Finset.sum_le_sum fun j hj => ?_
  rw [norm_mul, norm_mul, norm_neg, norm_mul]
  simp only [Complex.norm_ofNat, Complex.norm_natCast]
  have h := norm_exp_neg_two_mul_le hx1 j
  have hn := norm_nonneg (a j)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  calc ‖a j‖ * (‖Complex.exp (-(2 * (j : ℂ)) * x)‖ * (2 * j))
      ≤ ‖a j‖ * (Real.exp (2 * j) * (2 * j)) := by
        gcongr
    _ = 2 * (j : ℝ) * Real.exp (2 * j) * ‖a j‖ := by ring

/-- The iterates stay in the closed unit disc. -/
theorem norm_iterSeq_le {a : ℕ → ℂ} {N : ℕ} {q : ℝ} (hq1 : q ≤ 1)
    (hq : ∑ j ∈ Finset.Icc 1 N, 2 * (j : ℝ) * Real.exp (2 * j) * ‖a j‖ ≤ q) (k : ℕ) :
    ‖iterSeq a N k‖ ≤ 1 := by
  induction k with
  | zero => simp [iterSeq]
  | succ k ih => exact (norm_iterPhi_le hq ih).trans hq1

/-- Geometric convergence of the iterates to an approximate fixed point `w'` (`|w'| ≤ 1`). -/
theorem norm_iterSeq_sub_le {a : ℕ → ℂ} {N : ℕ} {q ε : ℝ} (hq1 : q < 1)
    (hq : ∑ j ∈ Finset.Icc 1 N, 2 * (j : ℝ) * Real.exp (2 * j) * ‖a j‖ ≤ q)
    {w : ℂ} (hw : ‖w‖ ≤ 1) (hε : ‖iterPhi a N w - w‖ ≤ ε) (k : ℕ) :
    ‖iterSeq a N k - w‖ ≤ q ^ k * ‖w‖ + ε / (1 - q) := by
  have hq0 : 0 ≤ q := (Finset.sum_nonneg fun j _ => by positivity).trans hq
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  have h1q : 0 < 1 - q := by linarith
  induction k with
  | zero =>
    simp only [iterSeq, zero_sub, norm_neg, pow_zero, one_mul]
    have : 0 ≤ ε / (1 - q) := by positivity
    linarith
  | succ k ih =>
    have hs := norm_iterSeq_le hq1.le hq k
    have h2 := norm_iterPhi_sub_le hq hs hw
    have h3 : ‖iterSeq a N (k + 1) - w‖ ≤ q * ‖iterSeq a N k - w‖ + ε := by
      calc ‖iterSeq a N (k + 1) - w‖
          = ‖(iterPhi a N (iterSeq a N k) - iterPhi a N w) + (iterPhi a N w - w)‖ := by
            simp only [iterSeq]; congr 1; ring
        _ ≤ ‖iterPhi a N (iterSeq a N k) - iterPhi a N w‖ + ‖iterPhi a N w - w‖ :=
            norm_add_le _ _
        _ ≤ q * ‖iterSeq a N k - w‖ + ε := add_le_add h2 hε
    calc ‖iterSeq a N (k + 1) - w‖ ≤ q * ‖iterSeq a N k - w‖ + ε := h3
      _ ≤ q * (q ^ k * ‖w‖ + ε / (1 - q)) + ε := by gcongr
      _ = q ^ (k + 1) * ‖w‖ + ε / (1 - q) := by field_simp; ring

end Singmaster.SqrtLog
