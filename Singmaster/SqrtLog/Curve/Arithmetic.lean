/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Statements

/-!
# The arithmetic inequality of the curve proposition

`curve_arith`: with `D = (k+1)(d+1)`, `W = D (D-1) / 2`, `R = x₀ / 2` and `BF = 3 x₀ e^{2ℓ}`,
if `r ≤ r_W ρ_G` then `D! (r/R)^W ∏_{(b,a)} R^a BF^b ≤ G / 3`.  All the work is a comparison of
logarithms; the slack is large.
-/

namespace Singmaster.SqrtLog

lemma curveR_sum_range (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma curveR_sum_fin (n : ℕ) : ∑ i : Fin n, ((i : ℕ) : ℝ) = n * (n - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) n, curveR_sum_range]

lemma curveR_prod (k d : ℕ) (R B : ℝ) (hR : 0 < R) (hB : 0 < B) :
    ∏ j : Fin (k + 1) × Fin (d + 1), (R ^ (j.2 : ℕ) * B ^ (j.1 : ℕ)) =
      Real.exp (((k + 1 : ℝ) * ((d + 1 : ℝ) * d / 2)) * Real.log R +
        ((d + 1 : ℝ) * ((k + 1 : ℝ) * k / 2)) * Real.log B) := by
  have h1 : ∀ j : Fin (k + 1) × Fin (d + 1), R ^ (j.2 : ℕ) * B ^ (j.1 : ℕ) =
      Real.exp (((j.2 : ℕ) : ℝ) * Real.log R + ((j.1 : ℕ) : ℝ) * Real.log B) := by
    intro j
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hR, Real.exp_log hB]
  rw [Finset.prod_congr rfl (fun j _ => h1 j), ← Real.exp_sum]
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ←
    Finset.mul_sum, curveR_sum_fin]
  push_cast
  ring

lemma curveR_W_cast (D : ℕ) : (((D * (D - 1) / 2 : ℕ)) : ℝ) = (D : ℝ) * ((D : ℝ) - 1) / 2 := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp
  obtain ⟨t, ht⟩ := Nat.even_mul_pred_self D
  have h : (D : ℝ) * ((D : ℝ) - 1) = t + t := by
    have := congrArg (fun n : ℕ => (n : ℝ)) ht
    simpa [Nat.cast_sub hD] using this
  have h2 : (t + t) / 2 = t := by omega
  rw [ht, h2, h]
  ring

lemma curveR_rho_pow (k d : ℕ) (h12 : 12 ≤ (k + 1) * (d + 1)) :
    curveRhoG k d ^ (((k + 1) * (d + 1)) * (((k + 1) * (d + 1)) - 1) / 2) =
      (curveG k d : ℝ) := by
  have hD : (12 : ℝ) ≤ (((k + 1) * (d + 1) : ℕ) : ℝ) := by exact_mod_cast h12
  have hne : (((k + 1) * (d + 1) : ℕ) : ℝ) * ((((k + 1) * (d + 1) : ℕ) : ℝ) - 1) / 2 ≠ 0 := by
    have : 0 < (((k + 1) * (d + 1) : ℕ) : ℝ) * ((((k + 1) * (d + 1) : ℕ) : ℝ) - 1) / 2 := by
      apply div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
    exact this.ne'
  unfold curveRhoG
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), curveR_W_cast, one_div,
    inv_mul_cancel₀ hne, Real.rpow_one]

/-- The exponent bound. -/
lemma curveR_exponent (k d : ℕ) (hk : 1 ≤ k) (L Λ lD : ℝ) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ)
    (hlD : 0 ≤ lD) :
    ((k + 1 : ℝ) * (d + 1) * (((k + 1 : ℝ) * (d + 1)) - 1) / 2) *
        (-(L / (k + 1)) - (Λ + 2 * lD + 1) / (d + 1)) +
      ((k + 1 : ℝ) * ((d + 1 : ℝ) * d / 2)) * L + ((d + 1 : ℝ) * ((k + 1 : ℝ) * k / 2)) * Λ ≤
      -(((k + 1 : ℝ) * (d + 1)) - 1) * (2 * lD + 1) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hd1 : (d + 1 : ℝ) ≠ 0 := by positivity
  have heq : ((k + 1 : ℝ) * (d + 1) * (((k + 1 : ℝ) * (d + 1)) - 1) / 2) *
        (-(L / (k + 1)) - (Λ + 2 * lD + 1) / (d + 1)) +
      ((k + 1 : ℝ) * ((d + 1 : ℝ) * d / 2)) * L + ((d + 1 : ℝ) * ((k + 1 : ℝ) * k / 2)) * Λ =
      -(L * k * (d + 1) / 2) - (k + 1) * d / 2 * Λ -
        (k + 1) * (((k + 1 : ℝ) * (d + 1)) - 1) / 2 * (2 * lD + 1) := by
    field_simp
    ring
  rw [heq]
  have h1 : 0 ≤ L * k * (d + 1) / 2 := by positivity
  have h2 : 0 ≤ (k + 1 : ℝ) * d / 2 * Λ := by positivity
  have hDm : 0 ≤ ((k + 1 : ℝ) * (d + 1)) - 1 := by nlinarith
  have h3 : (((k + 1 : ℝ) * (d + 1)) - 1) ≤
      (k + 1) * (((k + 1 : ℝ) * (d + 1)) - 1) / 2 := by nlinarith
  have h4 : (((k + 1 : ℝ) * (d + 1)) - 1) * (2 * lD + 1) ≤
      (k + 1) * (((k + 1 : ℝ) * (d + 1)) - 1) / 2 * (2 * lD + 1) :=
    mul_le_mul_of_nonneg_right h3 (by linarith)
  nlinarith

lemma curveR_rW (k d x₀ : ℕ) (ℓ : ℝ) (hx₀ : 2 ≤ x₀) :
    curveRW k d x₀ ℓ = ((x₀ : ℝ) / 2) *
      Real.exp (-(Real.log ((x₀ : ℝ) / 2) / (k + 1)) -
        (2 * ℓ + Real.log (3 * x₀) + 2 * Real.log (((k + 1) * (d + 1) : ℕ) : ℝ) + 1) /
          ((d : ℝ) + 1)) := by
  have hR : (0 : ℝ) < (x₀ : ℝ) / 2 := by
    have : (2 : ℝ) ≤ x₀ := by exact_mod_cast hx₀
    linarith
  unfold curveRW
  rw [Real.rpow_def_of_pos hR]
  have key : Real.exp (Real.log ((x₀ : ℝ) / 2) * ((k : ℝ) / (k + 1))) *
      Real.exp (-(2 * ℓ + Real.log (3 * x₀) + 2 * Real.log (((k + 1) * (d + 1) : ℕ) : ℝ) + 1) /
        ((d : ℝ) + 1)) = ((x₀ : ℝ) / 2) *
      Real.exp (-(Real.log ((x₀ : ℝ) / 2) / (k + 1)) -
        (2 * ℓ + Real.log (3 * x₀) + 2 * Real.log (((k + 1) * (d + 1) : ℕ) : ℝ) + 1) /
          ((d : ℝ) + 1)) := by
    have hexpR : ∀ z : ℝ, ((x₀ : ℝ) / 2) * Real.exp z =
        Real.exp (Real.log ((x₀ : ℝ) / 2) + z) := by
      intro z; rw [Real.exp_add, Real.exp_log hR]
    rw [hexpR, ← Real.exp_add]
    congr 1
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  exact key

lemma curveR_close {F Dr lD W x S G Q : ℝ} (hF : F ≤ Real.exp (Dr * lD))
    (hG : 0 < G) (hQ : Q ≤ Real.exp (W * x) * G) (hQ0 : 0 ≤ Q)
    (hT : W * x + S ≤ -(Dr - 1) * (2 * lD + 1)) (hDr : 12 ≤ Dr) (hlD : 0 ≤ lD) :
    F * Q * Real.exp S ≤ G / 3 := by
  have h1 : F * Q ≤ Real.exp (Dr * lD) * (Real.exp (W * x) * G) :=
    mul_le_mul hF hQ hQ0 (Real.exp_pos _).le
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos S).le
  have h3 : Real.exp (Dr * lD) * (Real.exp (W * x) * G) * Real.exp S =
      G * Real.exp (Dr * lD + (W * x + S)) := by
    rw [Real.exp_add, Real.exp_add]; ring
  have h4 : Dr * lD + (W * x + S) ≤ -(Dr - 1) := by nlinarith
  have h5 : Real.exp (-(Dr - 1)) * 3 ≤ 1 := by
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (Dr - 1)]
  have h6 := Real.exp_le_exp.2 h4
  calc F * Q * Real.exp S ≤ _ := h2
    _ = _ := h3
    _ ≤ G * Real.exp (-(Dr - 1)) := mul_le_mul_of_nonneg_left h6 hG.le
    _ ≤ G / 3 := by nlinarith

theorem curve_arith (k d x₀ : ℕ) (ℓ r : ℝ) (hk : 1 ≤ k) (hx₀ : 2 ≤ x₀)
    (h12 : 12 ≤ (k + 1) * (d + 1)) (hℓ : 0 ≤ ℓ) (hr0 : 0 < r)
    (hr : r ≤ curveRW k d x₀ ℓ * curveRhoG k d) :
    (((k + 1) * (d + 1)).factorial : ℝ) *
      (r / ((x₀ : ℝ) / 2)) ^ (((k + 1) * (d + 1)) * (((k + 1) * (d + 1)) - 1) / 2) *
      ∏ j : Fin (k + 1) × Fin (d + 1),
        (((x₀ : ℝ) / 2) ^ (j.2 : ℕ) * curveBF x₀ ℓ ^ (j.1 : ℕ)) ≤ (curveG k d : ℝ) / 3 := by
  have hx : (2 : ℝ) ≤ x₀ := by exact_mod_cast hx₀
  have hDr : (12 : ℝ) ≤ (((k + 1) * (d + 1) : ℕ) : ℝ) := by exact_mod_cast h12
  have hDcast : (((k + 1) * (d + 1) : ℕ) : ℝ) = ((k : ℝ) + 1) * ((d : ℝ) + 1) := by
    push_cast; ring
  have hRpos : (0 : ℝ) < (x₀ : ℝ) / 2 := by linarith
  have hR1 : (1 : ℝ) ≤ (x₀ : ℝ) / 2 := by linarith
  have hL : 0 ≤ Real.log ((x₀ : ℝ) / 2) := Real.log_nonneg hR1
  have hlD : 0 ≤ Real.log (((k + 1) * (d + 1) : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hG : (0 : ℝ) < (curveG k d : ℝ) := by
    unfold curveG
    have : 0 < (∏ a ∈ Finset.range (d + 1), a.factorial) ^ (k + 1) :=
      pow_pos (Finset.prod_pos fun a _ => Nat.factorial_pos a) _
    exact_mod_cast this
  -- the logarithm of `BF`
  set Λ : ℝ := 2 * ℓ + Real.log (3 * x₀) with hΛdef
  have hBF : curveBF x₀ ℓ = Real.exp Λ := by
    unfold curveBF
    rw [hΛdef, Real.exp_add, Real.exp_log (by positivity)]
    ring
  have hΛ0 : 0 ≤ Λ := by
    have : 0 ≤ Real.log (3 * (x₀ : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  have hlogBF : Real.log (curveBF x₀ ℓ) = Λ := by rw [hBF, Real.log_exp]
  have hBFpos : 0 < curveBF x₀ ℓ := by rw [hBF]; exact Real.exp_pos _
  -- the product
  have hP := curveR_prod k d ((x₀ : ℝ) / 2) (curveBF x₀ ℓ) hRpos hBFpos
  rw [hlogBF] at hP
  rw [hP]
  -- the radius
  have hρ : 0 ≤ curveRhoG k d := by unfold curveRhoG; positivity
  have hrW0 : 0 ≤ curveRW k d x₀ ℓ := by unfold curveRW; positivity
  have hrR : r / ((x₀ : ℝ) / 2) ≤
      (curveRW k d x₀ ℓ / ((x₀ : ℝ) / 2)) * curveRhoG k d := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hr hRpos.le
  have hpow := pow_le_pow_left₀ (div_nonneg hr0.le hRpos.le) hrR
    (((k + 1) * (d + 1)) * (((k + 1) * (d + 1)) - 1) / 2)
  rw [mul_pow, curveR_rho_pow k d h12] at hpow
  have hratio : curveRW k d x₀ ℓ / ((x₀ : ℝ) / 2) =
      Real.exp (-(Real.log ((x₀ : ℝ) / 2) / (k + 1)) -
        (Λ + 2 * Real.log (((k + 1) * (d + 1) : ℕ) : ℝ) + 1) / ((d : ℝ) + 1)) := by
    rw [curveR_rW k d x₀ ℓ hx₀, mul_div_cancel_left₀ _ hRpos.ne']
  rw [hratio, ← Real.exp_nat_mul, curveR_W_cast] at hpow
  -- factorial
  have hfact : (((k + 1) * (d + 1)).factorial : ℝ) ≤
      Real.exp ((((k + 1) * (d + 1) : ℕ) : ℝ) *
        Real.log (((k + 1) * (d + 1) : ℕ) : ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    exact_mod_cast Nat.factorial_le_pow _
  have hexp := curveR_exponent k d hk (Real.log ((x₀ : ℝ) / 2)) Λ
    (Real.log (((k + 1) * (d + 1) : ℕ) : ℝ)) hL hΛ0 hlD
  rw [← hDcast] at hexp
  exact curveR_close hfact hG hpow (by positivity) (by linarith) hDr hlD

end Singmaster.SqrtLog
