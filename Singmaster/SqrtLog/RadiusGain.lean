/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Parameters

/-!
# The radius gain `ρ_G`

A lower bound for the radius gain of Proposition 4.1': for `d ≥ 50`, `k ≥ 1`,
`log ρ_G ≥ (log d - 2)/(k + 1)`, where `ρ_G = G^{1/W}`, `G = (∏_{a ≤ d} a!)^{k+1}`,
`W = D (D - 1)/2`, `D = (k+1)(d+1)`.
-/

namespace Singmaster.SqrtLog

/-- `log a! ≥ a log a - a`. -/
theorem rhoG_aux_log_fact (a : ℕ) :
    (a : ℝ) * Real.log a - a ≤ Real.log (a.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have hapos : (0 : ℝ) < a := by exact_mod_cast ha
    have hf : (0 : ℝ) < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos a
    have h := Real.pow_div_factorial_le_exp (a : ℝ) hapos.le a
    have h2 : Real.log (((a : ℝ) ^ a) / (a.factorial : ℝ)) ≤ a := by
      calc Real.log (((a : ℝ) ^ a) / (a.factorial : ℝ)) ≤ Real.log (Real.exp a) :=
            Real.log_le_log (by positivity) h
        _ = a := Real.log_exp _
    rw [Real.log_div (by positivity) hf.ne', Real.log_pow] at h2
    linarith

/-- One-step bound for `f(x) = (x²/2) log x - x²/4`. -/
theorem rhoG_aux_step (n : ℕ) (hn : 1 ≤ n) :
    (((n + 1 : ℕ) : ℝ) ^ 2 / 2 * Real.log ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) ^ 2 / 4) ≤
      ((n : ℝ) ^ 2 / 2 * Real.log n - (n : ℝ) ^ 2 / 4) +
        ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) := by
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hxpos : (0 : ℝ) < n := by linarith
  have hl : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hx
  have hm : Real.log ((n : ℝ) + 1) ≤ Real.log n + 1 / n := by
    have h := Real.log_le_sub_one_of_pos (x := ((n : ℝ) + 1) / n) (by positivity)
    rw [Real.log_div (by positivity) hxpos.ne'] at h
    have : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    linarith
  have h3 : ((n : ℝ) ^ 2 - 1) / 2 * Real.log ((n : ℝ) + 1) ≤
      ((n : ℝ) ^ 2 - 1) / 2 * (Real.log n + 1 / n) :=
    mul_le_mul_of_nonneg_left hm (by nlinarith)
  have h4 : ((n : ℝ) ^ 2 - 1) / 2 * (1 / (n : ℝ)) ≤ n / 2 := by
    have : ((n : ℝ) ^ 2 - 1) / 2 * (1 / (n : ℝ)) = n / 2 - 1 / (2 * n) := by
      field_simp
    rw [this]
    have : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    linarith
  push_cast
  nlinarith [h3, h4, hl]

/-- `∑_{a ≤ d} a log a ≥ (d²/2) log d - d²/4`. -/
theorem rhoG_aux_sum_alogA (d : ℕ) :
    ((d : ℝ) ^ 2 / 2 * Real.log d - (d : ℝ) ^ 2 / 4) ≤
      ∑ a ∈ Finset.range (d + 1), (a : ℝ) * Real.log a := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have := rhoG_aux_step n hn
      linarith

/-- `∑_{a ≤ d} log a! ≥ (d²/2) log d - (3/4) d² - d/2`. -/
theorem rhoG_aux_sum_logfact (d : ℕ) :
    ((d : ℝ) ^ 2 / 2 * Real.log d - 3 / 4 * (d : ℝ) ^ 2 - d / 2) ≤
      ∑ a ∈ Finset.range (d + 1), Real.log (a.factorial : ℝ) := by
  have h1 : ∑ a ∈ Finset.range (d + 1), ((a : ℝ) * Real.log a - a) ≤
      ∑ a ∈ Finset.range (d + 1), Real.log (a.factorial : ℝ) :=
    Finset.sum_le_sum fun a _ => rhoG_aux_log_fact a
  have h2 : ∑ a ∈ Finset.range (d + 1), (a : ℝ) = (d : ℝ) * (d + 1) / 2 := by
    have := Finset.sum_range_id_mul_two (d + 1)
    have h : ((∑ a ∈ Finset.range (d + 1), a : ℕ) : ℝ) * 2 = ((d + 1) * d : ℕ) := by
      exact_mod_cast this
    push_cast at h
    rw [← Nat.cast_sum]
    push_cast at h ⊢
    linarith
  rw [Finset.sum_sub_distrib, h2] at h1
  have := rhoG_aux_sum_alogA d
  nlinarith

theorem rhoG_aux_log_le (d : ℕ) (hd : 50 ≤ d) : Real.log d ≤ d / 50 + 3 := by
  have hd' : (50 : ℝ) ≤ d := by exact_mod_cast hd
  have h := Real.log_le_sub_one_of_pos (x := (d : ℝ) / 50) (by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at h
  have h50 : Real.log 50 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp (4 : ℝ)
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 := Real.exp_one_gt_d9
    rw [h2]
    have h4 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    norm_num at h4
    linarith
  linarith

/-- `log a! ≥ a log a - a` (from `x^a / a! ≤ e^x`), `∑_{a ≤ d} a log a ≥ (d²/2) log d - d²/4`
(induction using convexity of `x ↦ (x²/2) log x - x²/4`, derivative `x log x`), hence
`∑_{a ≤ d} log a! ≥ (d²/2) log d - (3/4) d² - d/2`; with `W ≤ (k+1)² (d+1)²/2`,
`log ρ_G = (k+1) (∑ log a!)/W ≥ (d² log d - 1.5 d² - d)/((k+1)(d+1)²) ≥ (log d - 2)/(k+1)`
(`(2 log d + 1)/(d+1) ≤ 1/2` for `d ≥ 50`). -/
theorem rhoG_log_ge (k d : ℕ) (hk : 1 ≤ k) (hd : 50 ≤ d) :
    (Real.log d - 2) / ((k : ℝ) + 1) ≤ Real.log (curveRhoG k d) := by
  set S : ℝ := ∑ a ∈ Finset.range (d + 1), Real.log (a.factorial : ℝ) with hS
  have hfpos : ∀ a ∈ Finset.range (d + 1), (a.factorial : ℝ) ≠ 0 := fun a _ => by
    exact_mod_cast (Nat.factorial_pos a).ne'
  have hS0 : 0 ≤ S :=
    Finset.sum_nonneg fun a _ => Real.log_nonneg (Nat.one_le_cast.2 (Nat.factorial_pos a))
  have hGpos : (0 : ℝ) < (curveG k d : ℝ) := by
    unfold curveG
    have : 0 < ∏ a ∈ Finset.range (d + 1), a.factorial :=
      Finset.prod_pos fun a _ => Nat.factorial_pos a
    exact_mod_cast pow_pos this _
  have hlogG : Real.log (curveG k d : ℝ) = ((k : ℝ) + 1) * S := by
    unfold curveG
    push_cast
    rw [Real.log_pow, Real.log_prod hfpos]
    push_cast
    rfl
  have hd' : (50 : ℝ) ≤ d := by exact_mod_cast hd
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set D : ℝ := ((k : ℝ) + 1) * ((d : ℝ) + 1) with hD
  have hD2 : (2 : ℝ) ≤ D := by rw [hD]; nlinarith
  have hlog : Real.log (curveRhoG k d) = (1 / (D * (D - 1) / 2)) * (((k : ℝ) + 1) * S) := by
    unfold curveRhoG
    rw [Real.log_rpow hGpos, hlogG]
    push_cast
    rfl
  rw [hlog]
  have hW : 0 < D * (D - 1) / 2 := by nlinarith
  have hWle : D * (D - 1) / 2 ≤ D ^ 2 / 2 := by nlinarith
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hDsq : D ^ 2 = ((k : ℝ) + 1) ^ 2 * ((d : ℝ) + 1) ^ 2 := by rw [hD]; ring
  have hstep1 : 2 / D ^ 2 * (((k : ℝ) + 1) * S) ≤ 1 / (D * (D - 1) / 2) * (((k : ℝ) + 1) * S) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) hW]
    nlinarith
  refine le_trans ?_ hstep1
  have hSb := rhoG_aux_sum_logfact d
  have hlb := rhoG_aux_log_le d hd
  rw [hDsq, div_le_iff₀ hkpos]
  have hdp : (0 : ℝ) < ((d : ℝ) + 1) ^ 2 := by positivity
  have key : (Real.log d - 2) * ((d : ℝ) + 1) ^ 2 ≤ 2 * S := by
    nlinarith [mul_nonneg (sub_nonneg.2 hd') (sub_nonneg.2 hd')]
  have e : 2 / (((k : ℝ) + 1) ^ 2 * ((d : ℝ) + 1) ^ 2) * (((k : ℝ) + 1) * S) * ((k : ℝ) + 1)
      = 2 * S / ((d : ℝ) + 1) ^ 2 := by
    field_simp
  rw [e, le_div_iff₀ hdp]
  exact key

end Singmaster.SqrtLog
