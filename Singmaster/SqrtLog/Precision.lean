/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Parameters

/-!
# The precision `e^{-ℓ³}` beats `δ₃` and `δ₅`

Lemma 7.2' uses `δ = e^{-ℓ³}` both in Proposition 4.1' (`δ ≤ δ₃`) and in the zero estimate
(`δ ≤ δ₅`). Both inequalities follow from `log (1/δ₃), log (1/δ₅) ≤ 16 ℓ² (log M + 4) ≤ ℓ³`,
since `ℓ ≥ (log L)^{7/5}/2`. This replaces W's condition (7.2).
-/

namespace Singmaster.SqrtLog

theorem prec_rpow_ge {a : ℝ} (h : (2 : ℝ) ^ 25 ≤ a) : 1024 * a ≤ a ^ ((7 : ℝ) / 5) := by
  have ha : 0 ≤ a := le_trans (by positivity) h
  obtain ⟨x, hx⟩ : ∃ x, x = a ^ ((1 : ℝ) / 5) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ Real.rpow_nonneg ha _
  have h5 : x ^ 5 = a := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have h7 : a ^ ((7 : ℝ) / 5) = x ^ 7 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have h32 : 32 ≤ x := by
    by_contra hlt
    rw [not_le] at hlt
    have : x ^ 5 < 32 ^ 5 := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    norm_num at this h
    linarith
  rw [h7, ← h5]
  have h2 : 1024 ≤ x ^ 2 := by nlinarith
  have h57 : x ^ 7 = x ^ 5 * x ^ 2 := by ring
  rw [h57]
  have : 0 ≤ x ^ 5 := by positivity
  nlinarith

theorem prec_facts {Λ L M : ℝ} {x₀ : ℕ} (hΛ : (2 : ℝ) ^ 25 ≤ Λ) (hr : Regime Λ L M x₀) :
    1 ≤ M ∧ M ≤ L ∧ 1 ≤ (x₀ : ℝ) ∧ 1024 * Real.log L ≤ L / M ∧ L / x₀ ≤ L / M ∧
      L / M ≤ 2 * (L / x₀) ∧ 128 * (Real.log L + 17) ≤ L / x₀ := by
  have hlm : (2 : ℝ) ^ 25 ≤ Real.log L := hΛ.trans hr.lam_ge
  have h25 : (2 : ℝ) ^ 25 = 33554432 := by norm_num
  have hL : 1 < L := hr.one_lt
  have hq := prec_rpow_ge hlm
  have hq1 : 1 ≤ Real.log L ^ ((7 : ℝ) / 5) := by nlinarith
  have hM1 : 1 ≤ M := le_trans (Real.one_le_sqrt.mpr hL.le) hr.sqrt_le
  have hM0 : 0 < M := by linarith
  have hx1 : 1 ≤ (x₀ : ℝ) := hM1.trans hr.le_x₀
  have hx0 : 0 < (x₀ : ℝ) := by linarith
  have hmo := hr.le_mOne
  unfold mOne at hmo
  have hML : M ≤ L := hmo.trans (div_le_self (by linarith) hq1)
  have hbq : Real.log L ^ ((7 : ℝ) / 5) ≤ L / M := by
    rw [le_div_iff₀ (by linarith)] at hmo
    rw [le_div_iff₀ hM0]; linarith
  have hb : 1024 * Real.log L ≤ L / M := hq.trans hbq
  have hlx : L / x₀ ≤ L / M := div_le_div_of_nonneg_left (by linarith) hM0 hr.le_x₀
  have hxl : L / M ≤ 2 * (L / x₀) :=
    calc L / M = 2 * L / (2 * M) := by field_simp
      _ ≤ 2 * L / x₀ := div_le_div_of_nonneg_left (by linarith) hx0 hr.x₀_le
      _ = 2 * (L / x₀) := by ring
  refine ⟨hM1, hML, hx1, hb, hlx, hxl, ?_⟩
  linarith

theorem prec_exp_u {L : ℝ} (hL : 1 < L) : 18 * L ≤ Real.exp (Real.log L + 17) := by
  have h17 : 18 ≤ Real.exp 17 := by have := Real.add_one_le_exp (17 : ℝ); linarith
  rw [Real.exp_add, Real.exp_log (by linarith)]
  nlinarith

theorem prec_pow_le {a s : ℝ} (n : ℕ) (ha : 0 ≤ a) (h : a ≤ Real.exp s) :
    a ^ n ≤ Real.exp (n * s) := by
  rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ ha h n

theorem prec_fact_le {s : ℝ} (n : ℕ) (h : (n : ℝ) ≤ Real.exp s) :
    (n.factorial : ℝ) ≤ Real.exp (n * s) :=
  calc (n.factorial : ℝ) ≤ ((n ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_le_pow n
    _ = (n : ℝ) ^ n := by push_cast; ring
    _ ≤ _ := prec_pow_le n (Nat.cast_nonneg n) h

theorem prec_S_le {D d β u : ℝ} (hD0 : 0 ≤ D) (hDle : D ≤ 3 * β)
    (hdβ : d ≤ β) (hβ : 2 ≤ β) (hu : 1 ≤ u) :
    D * u + u + (d * D) * u + (2 * D) * (u + 2 * β) ≤ 20 * β ^ 2 * u := by
  have h1 : d * D ≤ β * (3 * β) := mul_le_mul hdβ hDle hD0 (by linarith)
  have h2 : (d * D) * u ≤ (β * (3 * β)) * u := mul_le_mul_of_nonneg_right h1 (by linarith)
  have h3 : D * u ≤ (3 * β) * u := mul_le_mul_of_nonneg_right hDle (by linarith)
  have h4 : (2 * D) * (u + 2 * β) ≤ (2 * (3 * β)) * (u + 2 * β) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have a : 0 ≤ β * u * (β - 2) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have b : 0 ≤ u * (β ^ 2 - 4) := mul_nonneg (by linarith) (by nlinarith)
  have c : 0 ≤ β ^ 2 * (u - 1) := mul_nonneg (by positivity) (by linarith)
  have e : 0 ≤ β ^ 2 * u := by positivity
  nlinarith

theorem prec_core3 {Λ L M : ℝ} {x₀ : ℕ} (hΛ : (2 : ℝ) ^ 25 ≤ Λ) (hr : Regime Λ L M x₀) :
    (curveδ3 2 (dd L M) x₀ (L / x₀))⁻¹ ≤ Real.exp ((L / x₀) ^ 3) := by
  obtain ⟨hM1, hML, hx1, hb, hlx, hxl, hl⟩ := prec_facts hΛ hr
  have hlm : (2 : ℝ) ^ 25 ≤ Real.log L := hΛ.trans hr.lam_ge
  have h25 : (2 : ℝ) ^ 25 = 33554432 := by norm_num
  have hL : 1 < L := hr.one_lt
  have hEu := prec_exp_u hL
  have hM0 : 0 < M := by linarith
  have hx0 : (0 : ℝ) < x₀ := by linarith
  have hda : 440 ≤ a0 2 := a0_two_ge
  have hd0 : (0 : ℝ) ≤ ((dd L M : ℕ) : ℝ) := Nat.cast_nonneg _
  have hdd : ((dd L M : ℕ) : ℝ) ≤ L / (a0 2 * M) :=
    Nat.floor_le (div_nonneg (by linarith) (by positivity))
  have hdd2 : L / (a0 2 * M) ≤ L / (2 * M) :=
    div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
  have hdd3 : L / (2 * M) = L / M / 2 := by field_simp
  have hβL : L / M ≤ L := div_le_self (by linarith) hM1
  generalize hβ : L / M = β at *
  generalize hℓ : L / (x₀ : ℝ) = ℓ at *
  generalize hlmd : Real.log L = lm at *
  generalize hu : lm + 17 = u at *
  generalize hd : dd L M = d at *
  have hu17 : 17 ≤ u := by linarith
  have hβ2 : 2 ≤ β := by linarith
  have hd1 : (d : ℝ) + 1 ≤ β := by linarith
  have hEL : L ≤ Real.exp u := by nlinarith
  have hMe : 7 * M ≤ Real.exp u := by nlinarith
  unfold curveδ3 curveBF
  rw [inv_inv]
  have hDr : (((2 + 1) * (d + 1) : ℕ) : ℝ) = 3 * ((d : ℝ) + 1) := by push_cast; ring
  generalize hD : (2 + 1) * (d + 1) = D at *
  have hD3 : (D : ℝ) ≤ 3 * β := by rw [hDr]; linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hDu : (D : ℝ) ≤ Real.exp u := by nlinarith
  have h4 : 2 * (D : ℝ) * ((2 : ℕ) : ℝ) ≤ Real.exp u := by norm_num; nlinarith
  have hF := prec_fact_le (s := u) D hDu
  have hx2 : (x₀ : ℝ) / 2 ≤ M := by linarith [hr.x₀_le]
  have hX : ((x₀ : ℝ) / 2) ^ (d * D) ≤ Real.exp (((d * D : ℕ) : ℝ) * u) :=
    prec_pow_le _ (by positivity) (hx2.trans (hML.trans hEL))
  have hE1 : Real.exp (2 * ℓ) ≤ Real.exp (2 * β) := Real.exp_le_exp.mpr (by linarith)
  have hE2 : 1 ≤ Real.exp (2 * β) := Real.one_le_exp (by linarith)
  have hBF : 3 * (x₀ : ℝ) * Real.exp (2 * ℓ) + 1 ≤ Real.exp (u + 2 * β) := by
    have h1 : 3 * (x₀ : ℝ) * Real.exp (2 * ℓ) ≤ 3 * (2 * M) * Real.exp (2 * β) := by
      gcongr
      exact hr.x₀_le
    have h2 : M * 1 ≤ M * Real.exp (2 * β) := mul_le_mul_of_nonneg_left hE2 hM0.le
    have h3 : 7 * M * Real.exp (2 * β) ≤ Real.exp u * Real.exp (2 * β) :=
      mul_le_mul_of_nonneg_right hMe (by positivity)
    rw [Real.exp_add]
    nlinarith
  have hY : (3 * (x₀ : ℝ) * Real.exp (2 * ℓ) + 1) ^ (2 * D) ≤
      Real.exp (((2 * D : ℕ) : ℝ) * (u + 2 * β)) := prec_pow_le _ (by positivity) hBF
  have hS := prec_S_le (D := D) (d := d) (u := u) (β := β) hD0 hD3
    (by linarith) hβ2 (by linarith)
  have hℓ0 : 0 < ℓ := by linarith
  have hS2 : 20 * β ^ 2 * u ≤ ℓ ^ 3 := by
    have h1 : β ^ 2 ≤ 4 * ℓ ^ 2 := by nlinarith
    have h80 : 80 * u ≤ ℓ := by linarith
    have hu0 : (0 : ℝ) ≤ u := by linarith
    calc 20 * β ^ 2 * u ≤ 20 * (4 * ℓ ^ 2) * u := by gcongr
      _ = (80 * u) * ℓ ^ 2 := by ring
      _ ≤ ℓ * ℓ ^ 2 := mul_le_mul_of_nonneg_right h80 (sq_nonneg ℓ)
      _ = ℓ ^ 3 := by ring
  calc _ = (D.factorial : ℝ) * (2 * (D : ℝ) * ((2 : ℕ) : ℝ)) * ((x₀ : ℝ) / 2) ^ (d * D) *
        (3 * (x₀ : ℝ) * Real.exp (2 * ℓ) + 1) ^ (2 * D) := by ring
    _ ≤ Real.exp (D * u) * Real.exp u * Real.exp (((d * D : ℕ) : ℝ) * u) *
        Real.exp (((2 * D : ℕ) : ℝ) * (u + 2 * β)) := by gcongr
    _ ≤ Real.exp (ℓ ^ 3) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      linarith

theorem param_delta3 : ∃ Λ : ℝ, ∀ (L M : ℝ) (x₀ : ℕ), Regime Λ L M x₀ →
    Real.exp (-(L / x₀) ^ 3) ≤ curveδ3 2 (dd L M) x₀ (L / x₀) := by
  refine ⟨2 ^ 25, fun L M x₀ hr => ?_⟩
  have hc := prec_core3 (le_refl _) hr
  have hpos : 0 < (curveδ3 2 (dd L M) x₀ (L / x₀))⁻¹ := by
    unfold curveδ3
    rw [inv_inv]
    have hx0 : (0 : ℝ) < x₀ := by
      have := (prec_facts (le_refl _) hr).2.2.1; linarith
    unfold curveBF
    positivity
  rw [Real.exp_neg]
  have := inv_anti₀ hpos hc
  rwa [inv_inv] at this

theorem param_delta5 : ∃ Λ : ℝ, ∀ (L M : ℝ) (x₀ : ℕ), Regime Λ L M x₀ →
    Real.exp (-(L / x₀) ^ 3) ≤ zeroδ5 2 L (x₀ : ℝ) := by
  refine ⟨2 ^ 25, fun L M x₀ hr => ?_⟩
  obtain ⟨hM1, hML, hx1, hb, hlx, hxl, hl⟩ := prec_facts (le_refl _) hr
  have hlm : (2 : ℝ) ^ 25 ≤ Real.log L := hr.lam_ge
  have h25 : (2 : ℝ) ^ 25 = 33554432 := by norm_num
  have hL : 1 < L := hr.one_lt
  have hEu := prec_exp_u hL
  have hM0 : 0 < M := by linarith
  have hx0 : (0 : ℝ) < x₀ := by linarith
  have hda : 440 ≤ a0 2 := a0_two_ge
  have hT : zeroT 2 L x₀ ≤ L / x₀ := by
    unfold zeroT
    exact div_le_div_of_nonneg_left (by linarith) hx0 (by nlinarith)
  have hT0 : 0 ≤ zeroT 2 L x₀ := by
    unfold zeroT; exact div_nonneg (by linarith) (by positivity)
  have hlog : Real.log (6 * x₀ + 6) ≤ Real.log L + 17 := by
    rw [Real.log_le_iff_le_exp (by linarith)]
    nlinarith [hr.x₀_le]
  have hlog0 : 0 ≤ Real.log (6 * (x₀ : ℝ) + 6) := Real.log_nonneg (by linarith)
  unfold zeroδ5
  apply Real.exp_le_exp.mpr
  generalize zeroT 2 L x₀ = T at *
  generalize Real.log (6 * (x₀ : ℝ) + 6) = g at *
  generalize L / (x₀ : ℝ) = ℓ at *
  generalize L / M = β at *
  generalize Real.log L = lm at *
  have hu : 0 ≤ lm + 17 := by linarith
  have h1 : (T + 1) * g ≤ (2 * ℓ) * (lm + 17) := by
    apply mul_le_mul (by linarith) hlog hlog0 (by linarith)
  have h2 : 36000 * (lm + 17) ≤ ℓ ^ 2 := by nlinarith
  have h3 : 36000 * ℓ * (lm + 17) ≤ ℓ ^ 3 := by nlinarith
  have : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [this]
  nlinarith

end Singmaster.SqrtLog
