/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Parameters

/-!
# Elementary parameter facts of the window lemma

For `k = 2` and `a₀ = a₀(2)`, with `ℓ = L / x₀`, `d = ⌊L / (a₀ M)⌋`, `D = 3 (d + 1)`,
`T = L / (a₀ x₀)` and `η₀ = 2 (log x₀ + 4) / x₀ + 2 e^{-ℓ/5}`:

* (P1) `x₀ ≥ e^{30}`;
* (P2) `ℓ ≥ 100 log x₀`;
* (P3) `d ≥ 50`, so `D ≥ 12`;
* (P4) `T ≥ 10 (k + 1)² = 90` and `d ≤ 2 T`;
* (P5) `k η₀ ≤ 0.09`;
* (P6) `r_M ≥ 2`;

and the count for a window with fewer than `D` points. Each has the form "there is `Λ` such that
in `Regime Λ L M x₀` (`log L ≥ Λ`, `√L ≤ M ≤ L/(log L)^{7/5}`, `x₀ ∈ [M, 2M]`) the fact holds".
All follow from `a₀ ≥ 440` (`a0_two_ge`) and `d + 1 > L/(a₀ M) ≥ (log L)^{7/5}/a₀`,
`ℓ ≥ (log L)^{7/5}/2`, `log x₀ ≤ log (2L) = log L + log 2`, `x₀ ≥ √L`, taking `log L` large
(`7/5 > 1`).
-/

namespace Singmaster.SqrtLog

/-- Threshold making `K ≤ (log L)^{7/5}` and `K log L ≤ (log L)^{7/5}`. -/
noncomputable def pbΛ (K : ℝ) : ℝ := max 1 (K ^ ((5 : ℝ) / 2))

theorem pb_rpow_ge {K s : ℝ} (hK : 0 < K) (hs : K ^ ((5 : ℝ) / 2) ≤ s) :
    K * s ≤ s ^ ((7 : ℝ) / 5) := by
  have hs0 : 0 < s := lt_of_lt_of_le (Real.rpow_pos_of_pos hK _) hs
  have h2 : K ≤ s ^ ((2 : ℝ) / 5) :=
    calc K = (K ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5) := by
          rw [← Real.rpow_mul hK.le]; norm_num
      _ ≤ s ^ ((2 : ℝ) / 5) := Real.rpow_le_rpow (by positivity) hs (by norm_num)
  have h3 : s ^ ((7 : ℝ) / 5) = s * s ^ ((2 : ℝ) / 5) := by
    have := Real.rpow_add hs0 1 ((2 : ℝ) / 5)
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  rw [h3]; nlinarith

theorem pb_both {K s : ℝ} (hK : 0 < K) (hs : pbΛ K ≤ s) :
    K * s ≤ s ^ ((7 : ℝ) / 5) ∧ K ≤ s ^ ((7 : ℝ) / 5) := by
  have h1 : 1 ≤ s := (le_max_left _ _).trans hs
  have h := pb_rpow_ge hK ((le_max_right _ _).trans hs)
  exact ⟨h, by nlinarith⟩

theorem pb_mul {Λ L M : ℝ} (h : RegimeM Λ L M) :
    Real.log L ^ ((7 : ℝ) / 5) * M ≤ L := by
  have hs : 0 < Real.log L := Real.log_pos h.one_lt
  have := h.le_mOne
  unfold mOne at this
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hs _)] at this
  linarith

theorem pb_M_pos {Λ L M : ℝ} (h : RegimeM Λ L M) : 0 < M :=
  lt_of_lt_of_le (Real.sqrt_pos.2 (by linarith [h.one_lt])) h.sqrt_le

theorem pb_x_pos {Λ L M : ℝ} {x₀ : ℕ} (h : Regime Λ L M x₀) : 0 < (x₀ : ℝ) :=
  lt_of_lt_of_le (pb_M_pos h.toRegimeM) h.le_x₀

theorem pb_ell {Λ L M : ℝ} {x₀ : ℕ} (h : Regime Λ L M x₀) :
    Real.log L ^ ((7 : ℝ) / 5) / 2 ≤ L / x₀ := by
  have hM := pb_M_pos h.toRegimeM
  have hx := pb_x_pos h
  have h1 := pb_mul h.toRegimeM
  rw [div_le_div_iff₀ (by norm_num) hx]
  nlinarith [h.x₀_le, Real.rpow_pos_of_pos (Real.log_pos h.one_lt) ((7 : ℝ) / 5)]

/-- (P1) `x₀ ≥ e^{30}` (as `x₀ ≥ √L`). -/
theorem param_exp30 : ∃ Λ : ℝ, ∀ (L M : ℝ) (x₀ : ℕ), Regime Λ L M x₀ → Real.exp 30 ≤ (x₀ : ℝ) := by
  refine ⟨60, fun L M x₀ h => ?_⟩
  have hL : 0 < L := by linarith [h.one_lt]
  have h1 : Real.exp 30 ≤ Real.sqrt L := by
    rw [Real.le_sqrt (Real.exp_pos _).le hL.le, sq, ← Real.exp_add]
    calc Real.exp (30 + 30) ≤ Real.exp (Real.log L) :=
          Real.exp_le_exp.2 (by linarith [h.lam_ge])
      _ = L := Real.exp_log hL
  exact h1.trans (h.sqrt_le.trans h.le_x₀)

theorem pb_exp30_ge : (10 : ℝ) ^ 6 ≤ Real.exp 30 := by
  have h3 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have : Real.exp 30 = Real.exp 3 ^ 10 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc (10 : ℝ) ^ 6 ≤ 4 ^ 10 := by norm_num
    _ ≤ Real.exp 3 ^ 10 := pow_le_pow_left₀ (by norm_num) h3 10

/-- (P2) `ℓ = L/x₀ ≥ 100 log x₀`. -/
theorem param_logx0 :
    ∃ Λ : ℝ, ∀ (L M : ℝ) (x₀ : ℕ), Regime Λ L M x₀ → 100 * Real.log (x₀ : ℝ) ≤ L / x₀ := by
  refine ⟨pbΛ 400, fun L M x₀ h => ?_⟩
  have hs : 0 < Real.log L := Real.log_pos h.one_lt
  have hL : 0 < L := by linarith [h.one_lt]
  obtain ⟨hb1, hb2⟩ := pb_both (by norm_num : (0 : ℝ) < 400) h.lam_ge
  have hM := pb_M_pos h.toRegimeM
  have hx := pb_x_pos h
  have hm := pb_mul h.toRegimeM
  have hML : M ≤ L := by nlinarith
  have hlog : Real.log (x₀ : ℝ) ≤ 2 * Real.log L := by
    have : Real.log (x₀ : ℝ) ≤ Real.log (2 * L) :=
      Real.log_le_log hx (by linarith [h.x₀_le])
    rw [Real.log_mul (by norm_num) hL.ne'] at this
    linarith [Real.log_two_lt_d9, h.lam_ge, (le_max_left (1 : ℝ) ((400 : ℝ) ^ ((5 : ℝ) / 2))).trans
      (show pbΛ 400 ≤ Real.log L from h.lam_ge)]
  linarith [pb_ell h]

/-- (P3) `d ≥ 50`, so `D = 3(d+1) ≥ 12`. -/
theorem param_d50 : ∃ Λ : ℝ, ∀ L M : ℝ, RegimeM Λ L M → 50 ≤ dd L M := by
  have ha : 440 ≤ a0 2 := a0_two_ge
  refine ⟨pbΛ (50 * a0 2), fun L M h => ?_⟩
  obtain ⟨_, hb⟩ := pb_both (by linarith : 0 < 50 * a0 2) h.lam_ge
  have hM := pb_M_pos h
  have hm := pb_mul h
  unfold dd
  apply Nat.le_floor
  push_cast
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- (P4) `T = L/(a₀ x₀) ≥ 90 = 10 (k+1)²`. -/
theorem param_T90 :
    ∃ Λ : ℝ, ∀ (L M : ℝ) (x₀ : ℕ), Regime Λ L M x₀ → 90 ≤ zeroT 2 L (x₀ : ℝ) := by
  have ha : 440 ≤ a0 2 := a0_two_ge
  refine ⟨pbΛ (180 * a0 2), fun L M x₀ h => ?_⟩
  obtain ⟨_, hb⟩ := pb_both (by linarith : 0 < 180 * a0 2) h.lam_ge
  have hM := pb_M_pos h.toRegimeM
  have hx := pb_x_pos h
  have hm := pb_mul h.toRegimeM
  unfold zeroT
  rw [le_div_iff₀ (by positivity)]
  nlinarith [h.x₀_le]

/-- (P4) `d ≤ 2T` (`x₀ ≤ 2M` and `d ≤ L/(a₀ M)`). -/
theorem param_d_le :
    ∃ Λ : ℝ, ∀ (L M : ℝ) (x₀ : ℕ), Regime Λ L M x₀ → (dd L M : ℝ) ≤ 2 * zeroT 2 L (x₀ : ℝ) := by
  have ha : 440 ≤ a0 2 := a0_two_ge
  refine ⟨0, fun L M x₀ h => ?_⟩
  have hM := pb_M_pos h.toRegimeM
  have hx := pb_x_pos h
  have hL : 0 < L := by linarith [h.one_lt]
  have ha0 : 0 < a0 2 := by linarith
  have h1 : (dd L M : ℝ) ≤ L / (a0 2 * M) := Nat.floor_le (by positivity)
  refine h1.trans ?_
  unfold zeroT
  rw [div_le_iff₀ (by positivity)]
  have e : 2 * (L / (a0 2 * x₀)) * (a0 2 * M) = L * (2 * M / x₀) := by field_simp
  rw [e]
  have : 1 ≤ 2 * M / x₀ := by rw [le_div_iff₀ hx]; linarith [h.x₀_le]
  nlinarith

/-- (P5) `k η₀ ≤ 0.09` for `k = 2`, `η₀ = 2 (log x₀ + 4)/x₀ + 2 e^{-ℓ/5}`. -/
theorem param_eta : ∃ Λ : ℝ, ∀ (L M : ℝ) (x₀ : ℕ), Regime Λ L M x₀ →
    2 * (2 * (Real.log (x₀ : ℝ) + 4) / x₀ + 2 * Real.exp (-(L / x₀) / 5)) ≤ 9 / 100 := by
  obtain ⟨Λ1, h1⟩ := param_exp30
  refine ⟨max Λ1 (pbΛ 1000), fun L M x₀ h => ?_⟩
  have hr1 : Regime Λ1 L M x₀ := h.mono (le_max_left _ _)
  have hr2 : Regime (pbΛ 1000) L M x₀ := h.mono (le_max_right _ _)
  have hx := pb_x_pos h
  have hx30 := h1 L M x₀ hr1
  have hx6 : (10 : ℝ) ^ 6 ≤ x₀ := pb_exp30_ge.trans hx30
  obtain ⟨_, hb⟩ := pb_both (by norm_num : (0 : ℝ) < 1000) hr2.lam_ge
  have hell : 500 ≤ L / x₀ := by linarith [pb_ell hr2]
  -- exponential term
  have hexp : Real.exp (-(L / x₀) / 5) ≤ 1 / 100 := by
    have e1 : -(L / (x₀ : ℝ)) / 5 = -((L / x₀) / 5) := by ring
    rw [e1, Real.exp_neg]
    have : (101 : ℝ) ≤ Real.exp ((L / x₀) / 5) := by
      linarith [Real.add_one_le_exp ((L / (x₀ : ℝ)) / 5)]
    have h0 : (0 : ℝ) < Real.exp ((L / x₀) / 5) := Real.exp_pos _
    rw [inv_le_comm₀ h0 (by norm_num)]
    linarith
  -- log term
  set r := Real.sqrt (x₀ : ℝ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hx
  have hrr : r * r = x₀ := Real.mul_self_sqrt hx.le
  have hr1000 : 1000 ≤ r := by
    rw [hr, Real.le_sqrt (by norm_num) hx.le]; linarith
  have hlr : Real.log (x₀ : ℝ) ≤ 2 * (r - 1) := by
    have := Real.log_le_sub_one_of_pos hr0
    have e : Real.log r = Real.log (x₀ : ℝ) / 2 := Real.log_sqrt hx.le
    linarith
  have hlog : 2 * (Real.log (x₀ : ℝ) + 4) / x₀ ≤ 3 / 100 / 2 := by
    rw [div_le_iff₀ hx]
    nlinarith
  linarith

/-- The small-window count: `D - 1 = 3d + 2 ≤ L/M` (since `3/a₀ + 2M/L ≤ 1`). -/
theorem param_count_small : ∃ Λ : ℝ, ∀ L M : ℝ, RegimeM Λ L M → 3 * (dd L M : ℝ) + 2 ≤ L / M := by
  have ha : 440 ≤ a0 2 := a0_two_ge
  refine ⟨pbΛ 4, fun L M h => ?_⟩
  obtain ⟨_, hb⟩ := pb_both (by norm_num : (0 : ℝ) < 4) h.lam_ge
  have hM := pb_M_pos h
  have hL : 0 < L := by linarith [h.one_lt]
  have hm := pb_mul h
  have hq : 4 ≤ L / M := by
    rw [le_div_iff₀ hM]; nlinarith
  have h1 : (dd L M : ℝ) ≤ L / (a0 2 * M) := Nat.floor_le (by positivity)
  have e : L / (a0 2 * M) = (L / M) / a0 2 := by field_simp
  rw [e, le_div_iff₀ (by linarith)] at h1
  have hd0 : (0 : ℝ) ≤ dd L M := Nat.cast_nonneg _
  nlinarith

/-- (P6) `r_M ≥ 2`: `M/(4a₀) ≥ √L/(4a₀) ≥ 2` and `c₂ (M L)^{1/3} ≥ c₂ L^{1/2} ≥ 2`
(`log (c₂ √L) = (log L)/2 - 2a₀ - 5/3 - (1/3) log (8 a₀)`), for `log L` large. -/
theorem param_rM_ge : ∃ Λ : ℝ, ∀ L M : ℝ, RegimeM Λ L M → 2 ≤ rM L M := by
  have ha : 440 ≤ a0 2 := a0_two_ge
  have ha0 : 0 < a0 2 := by linarith
  set B : ℝ := Real.exp (2 * a0 2 + 5 / 3) * (8 * a0 2) ^ ((1 : ℝ) / 3) with hB
  have hB0 : 0 < B := by positivity
  have hcB : c2 * B = 1 := by
    unfold c2
    have e1 : Real.exp (-2 * a0 2 - 5 / 3) * Real.exp (2 * a0 2 + 5 / 3) = 1 := by
      rw [← Real.exp_add]; simp
    have e2 : (8 * a0 2) ^ (-(1 : ℝ) / 3) * (8 * a0 2) ^ ((1 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    calc Real.exp (-2 * a0 2 - 5 / 3) * (8 * a0 2) ^ (-(1 : ℝ) / 3) * B
        = (Real.exp (-2 * a0 2 - 5 / 3) * Real.exp (2 * a0 2 + 5 / 3)) *
          ((8 * a0 2) ^ (-(1 : ℝ) / 3) * (8 * a0 2) ^ ((1 : ℝ) / 3)) := by rw [hB]; ring
      _ = 1 := by rw [e1, e2]; norm_num
  refine ⟨max (Real.log ((2 * B) ^ 2)) (Real.log ((8 * a0 2) ^ 2)), fun L M h => ?_⟩
  have hL : 0 < L := by linarith [h.one_lt]
  have hM := pb_M_pos h
  have hlam := h.lam_ge
  have hL1 : (2 * B) ^ 2 ≤ L := by
    calc (2 * B) ^ 2 = Real.exp (Real.log ((2 * B) ^ 2)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (Real.log L) := Real.exp_le_exp.2 ((le_max_left _ _).trans hlam)
      _ = L := Real.exp_log hL
  have hL2 : (8 * a0 2) ^ 2 ≤ L := by
    calc (8 * a0 2) ^ 2 = Real.exp (Real.log ((8 * a0 2) ^ 2)) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (Real.log L) := Real.exp_le_exp.2 ((le_max_right _ _).trans hlam)
      _ = L := Real.exp_log hL
  have hs1 : 2 * B ≤ Real.sqrt L := (Real.le_sqrt (by positivity) hL.le).2 hL1
  have hs2 : 8 * a0 2 ≤ Real.sqrt L := (Real.le_sqrt (by positivity) hL.le).2 hL2
  unfold rM
  refine le_min ?_ ?_
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [h.sqrt_le]
  · have h3 : Real.sqrt L ≤ (M * L) ^ ((1 : ℝ) / 3) := by
      have hc : Real.sqrt L ^ 3 ≤ M * L := by
        have : Real.sqrt L ^ 3 = L * Real.sqrt L := by
          have := Real.sq_sqrt hL.le
          calc Real.sqrt L ^ 3 = Real.sqrt L ^ 2 * Real.sqrt L := by ring
            _ = L * Real.sqrt L := by rw [this]
        rw [this]; nlinarith [h.sqrt_le]
      calc Real.sqrt L = (Real.sqrt L ^ 3) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg _)]; norm_num
        _ ≤ (M * L) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) hc (by norm_num)
    calc (2 : ℝ) = c2 * (2 * B) := by linarith [hcB]
      _ ≤ c2 * Real.sqrt L := mul_le_mul_of_nonneg_left hs1 c2_pos.le
      _ ≤ c2 * (M * L) ^ ((1 : ℝ) / 3) := mul_le_mul_of_nonneg_left h3 c2_pos.le

end Singmaster.SqrtLog
