/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.RadiusGain

/-!
# The window radius is below `r_W ρ_G`

Step (a) of Lemma 7.2': `r_M ≤ r_W ρ_G` for the parameters of the window lemma, so that the
window radius is admissible in Proposition 4.1'. It uses `(2ℓ + log (3x₀) + 2 log D + 1)/(d+1)
≤ 2a₀ + 1` (W p. 12) and `log ρ_G ≥ (log d - 2)/3` (`rhoG_log_ge`).
-/

namespace Singmaster.SqrtLog

/-- Large-`log L` consequences: `4 ≤ ℓ` and `13 a ℓ ≤ ℓ^{7/5}`. -/
theorem radius_aux_LL {a ℓ : ℝ} (ha : 440 ≤ a) (h : max 4 ((13 * a) ^ ((5 : ℝ) / 2)) ≤ ℓ) :
    4 ≤ ℓ ∧ 13 * a * ℓ ≤ ℓ ^ ((7 : ℝ) / 5) := by
  have h4 : 4 ≤ ℓ := (le_max_left _ _).trans h
  have hℓ : 0 < ℓ := by linarith
  have h2 : (13 * a) ^ ((5 : ℝ) / 2) ≤ ℓ := (le_max_right _ _).trans h
  have h13 : 0 ≤ 13 * a := by linarith
  have h3 : 13 * a ≤ ℓ ^ ((2 : ℝ) / 5) := by
    calc 13 * a = ((13 * a) ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5) := by
          rw [← Real.rpow_mul h13]; norm_num
      _ ≤ ℓ ^ ((2 : ℝ) / 5) :=
          Real.rpow_le_rpow (Real.rpow_nonneg h13 _) h2 (by norm_num)
  refine ⟨h4, ?_⟩
  have : ℓ ^ ((7 : ℝ) / 5) = ℓ * ℓ ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_one_add' hℓ.le (by norm_num)]; norm_num
  rw [this]
  nlinarith

/-- `(M/2)^{2/3} (L/(2 a M))^{1/3} = (8a)^{-1/3} (M L)^{1/3}`. -/
theorem radius_aux_rpow {a L M : ℝ} (ha : 0 < a) (hL : 0 < L) (hM : 0 < M) :
    (M / 2) ^ ((2 : ℝ) / 3) * (L / (2 * a * M)) ^ ((1 : ℝ) / 3) =
      (8 * a) ^ (-(1 : ℝ) / 3) * (M * L) ^ ((1 : ℝ) / 3) := by
  have h1 : 0 < (M / 2) ^ ((2 : ℝ) / 3) * (L / (2 * a * M)) ^ ((1 : ℝ) / 3) := by positivity
  have h2 : 0 < (8 * a) ^ (-(1 : ℝ) / 3) * (M * L) ^ ((1 : ℝ) / 3) := by positivity
  refine Real.log_injOn_pos (Set.mem_Ioi.2 h1) (Set.mem_Ioi.2 h2) ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_rpow (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow (by positivity), Real.log_div hM.ne' (by norm_num),
    Real.log_div hL.ne' (by positivity), Real.log_mul (by positivity) hM.ne',
    Real.log_mul (by positivity) ha.ne', Real.log_mul (by positivity) ha.ne',
    Real.log_mul hM.ne' hL.ne']
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [h8]
  ring

/-- Lemma 7.2'(a). Proof: put `β = L/M`, `a = a₀(2)`; `d + 1 > L/(a M) ≥ β/a` gives
`ℓ = L/x₀ ≤ β < a (d + 1)`; `log (3 x₀) + 2 log D + 1 ≤ 3 log L + 16 ≤ d + 1` (`D = 3(d+1) ≤ 6 L`,
`x₀ ≤ 2 M ≤ 2 L`, `d + 1 > 13 log L`), so
`(2ℓ + log (3 x₀) + 2 log D + 1)/(d+1) ≤ 2a + 1` and
`r_W ≥ (x₀/2)^{2/3} e^{-2a-1} ≥ (M/2)^{2/3} e^{-2a-1}`. By `rhoG_log_ge` (`k = 2`, `d ≥ 50`),
`ρ_G ≥ e^{(log d - 2)/3}`, and `d ≥ L/(2 a M)`. Multiplying,
`r_W ρ_G ≥ e^{-2a - 5/3} (M/2)^{2/3} (L/(2aM))^{1/3} = c₂ (M L)^{1/3} ≥ r_M`. -/
theorem param_radius : ∃ Λ : ℝ, ∀ (L M : ℝ) (x₀ : ℕ), Regime Λ L M x₀ →
    rM L M ≤ curveRW 2 (dd L M) x₀ (L / x₀) * curveRhoG 2 (dd L M) := by
  refine ⟨max 4 ((13 * a0 2) ^ ((5 : ℝ) / 2)), ?_⟩
  intro L M x₀ hr
  have ha : 440 ≤ a0 2 := a0_two_ge
  have ha0 : 0 < a0 2 := by linarith
  obtain ⟨hLL4, hP⟩ := radius_aux_LL ha hr.lam_ge
  have hL1 : 1 < L := hr.one_lt
  have hL0 : 0 < L := by linarith
  have hM1 : 1 ≤ M := by
    have : 1 ≤ Real.sqrt L := Real.one_le_sqrt.2 hL1.le
    exact this.trans hr.sqrt_le
  have hM0 : 0 < M := by linarith
  have hx0 : 0 < (x₀ : ℝ) := by linarith [hr.le_x₀]
  set ℓ := Real.log L with hℓdef
  set P := ℓ ^ ((7 : ℝ) / 5) with hPdef
  have hPpos : 0 < P := Real.rpow_pos_of_pos (by linarith) _
  have hMP : M * P ≤ L := by
    have := hr.le_mOne
    unfold mOne at this
    rwa [le_div_iff₀ hPpos] at this
  -- the degree
  set q := L / (a0 2 * M) with hq
  have hq0 : 0 ≤ q := by positivity
  have hqP : P / a0 2 ≤ q := by
    rw [hq, div_le_div_iff₀ ha0 (by positivity)]
    nlinarith
  have hq52 : 13 * ℓ ≤ q := by
    refine le_trans ?_ hqP
    rw [le_div_iff₀ ha0]
    linarith
  have hqL : q ≤ L := by
    have h1 : 1 ≤ a0 2 * M := by nlinarith
    rw [hq, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hL0.le]
  have hd1 : q < (dd L M : ℝ) + 1 := Nat.lt_floor_add_one q
  have hd2 : q - 1 < (dd L M : ℝ) := Nat.sub_one_lt_floor q
  have hd3 : (dd L M : ℝ) ≤ q := Nat.floor_le hq0
  set d := dd L M with hd
  have hd50 : 50 ≤ d := by
    have : (50 : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have hdq : q / 2 ≤ d := by linarith
  have hdpos : (0 : ℝ) < d := by linarith
  -- bound on the exponent of `r_W`
  have hML : M ≤ L := by
    have hP1 : 1 ≤ P := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hP1 hM0.le]
  have hlog6 : Real.log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith
  have hlogA : Real.log (3 * (x₀ : ℝ)) ≤ 5 + ℓ := by
    calc Real.log (3 * (x₀ : ℝ)) ≤ Real.log (6 * L) :=
          Real.log_le_log (by positivity) (by linarith [hr.x₀_le])
      _ = Real.log 6 + ℓ := Real.log_mul (by norm_num) hL0.ne'
      _ ≤ 5 + ℓ := by linarith
  have hlogB : Real.log (3 * ((d : ℝ) + 1)) ≤ 5 + ℓ := by
    calc Real.log (3 * ((d : ℝ) + 1)) ≤ Real.log (6 * L) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 6 + ℓ := Real.log_mul (by norm_num) hL0.ne'
      _ ≤ 5 + ℓ := by linarith
  have hN : Real.log (3 * (x₀ : ℝ)) + 2 * Real.log (3 * ((d : ℝ) + 1)) + 1 ≤ (d : ℝ) + 1 := by
    linarith
  have hlx : L / x₀ ≤ a0 2 * ((d : ℝ) + 1) := by
    have h1 : L / x₀ ≤ L / M := div_le_div_of_nonneg_left hL0.le hM0 hr.le_x₀
    have h2 : L / M < a0 2 * ((d : ℝ) + 1) := by
      have : q * a0 2 = L / M := by
        rw [hq]; field_simp
      nlinarith
    linarith
  have hfrac : (2 * (L / x₀) + Real.log (3 * (x₀ : ℝ)) +
      2 * Real.log (3 * ((d : ℝ) + 1)) + 1) / ((d : ℝ) + 1) ≤ 2 * a0 2 + 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hRW : (M / 2) ^ ((2 : ℝ) / 3) * Real.exp (-(2 * a0 2 + 1)) ≤
      curveRW 2 d x₀ (L / x₀) := by
    unfold curveRW
    have e1 : ((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) + 1) = 2 / 3 := by norm_num
    have e2 : ((((2 : ℕ) + 1) * (d + 1) : ℕ) : ℝ) = 3 * ((d : ℝ) + 1) := by push_cast; ring
    rw [e1, e2]
    refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
    · exact Real.rpow_le_rpow (by positivity) (by linarith [hr.le_x₀]) (by norm_num)
    · apply Real.exp_le_exp.2
      rw [neg_div]
      exact neg_le_neg hfrac
  -- the Gamma factor
  have hrho : Real.exp (-(2 : ℝ) / 3) * (L / (2 * a0 2 * M)) ^ ((1 : ℝ) / 3) ≤
      curveRhoG 2 d := by
    have h := rhoG_log_ge 2 d (by norm_num) hd50
    have hpos : 0 < curveRhoG 2 d := by
      unfold curveRhoG curveG
      apply Real.rpow_pos_of_pos
      have : ∀ a ∈ Finset.range (d + 1), (0 : ℝ) < a.factorial := fun a _ => by positivity
      have h0 : 0 < ∏ a ∈ Finset.range (d + 1), (a.factorial : ℝ) := Finset.prod_pos this
      have : (0 : ℝ) < ((∏ a ∈ Finset.range (d + 1), a.factorial : ℕ) : ℝ) := by
        push_cast; exact h0
      exact_mod_cast pow_pos this _
    have hq' : L / (2 * a0 2 * M) = q / 2 := by rw [hq]; field_simp
    rw [hq']
    have hlogq : Real.log (q / 2) ≤ Real.log d :=
      Real.log_le_log (by linarith) hdq
    rw [← Real.log_le_log_iff (by positivity) hpos]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_rpow (by linarith)]
    have : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [this] at h
    linarith
  have hc : c2 * (M * L) ^ ((1 : ℝ) / 3) =
      ((M / 2) ^ ((2 : ℝ) / 3) * Real.exp (-(2 * a0 2 + 1))) *
        (Real.exp (-(2 : ℝ) / 3) * (L / (2 * a0 2 * M)) ^ ((1 : ℝ) / 3)) := by
    have e : Real.exp (-2 * a0 2 - 5 / 3) =
        Real.exp (-(2 * a0 2 + 1)) * Real.exp (-(2 : ℝ) / 3) := by
      rw [← Real.exp_add]; congr 1; ring
    have r := radius_aux_rpow ha0 hL0 hM0
    unfold c2
    calc Real.exp (-2 * a0 2 - 5 / 3) * (8 * a0 2) ^ (-(1 : ℝ) / 3) * (M * L) ^ ((1 : ℝ) / 3)
        = Real.exp (-2 * a0 2 - 5 / 3) *
          ((8 * a0 2) ^ (-(1 : ℝ) / 3) * (M * L) ^ ((1 : ℝ) / 3)) := by ring
      _ = _ := by rw [← r, e]; ring
  calc rM L M ≤ c2 * (M * L) ^ ((1 : ℝ) / 3) := min_le_right _ _
    _ = _ := hc
    _ ≤ _ := mul_le_mul hRW hrho (by positivity) (le_trans (by positivity) hRW)

end Singmaster.SqrtLog
