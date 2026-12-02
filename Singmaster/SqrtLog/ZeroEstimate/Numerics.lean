/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.ZeroEstimate.Defs

/-!
# Numerical inequalities of the zero estimate

The five numerical statements of `ZeroEstimate.Defs`: `numParam`, `numCb`, `numFinal`, `numJensen`,
`numA0` (W Proposition 6.1, (6.5), (6.6) and the end of the proof).
-/

namespace Singmaster.SqrtLog

open Metric Polynomial

/-! ### `a₀ ≥ 280` -/

theorem numA0 : NumA0Statement := by
  intro k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hP : (28 : ℝ) ≤ 16 * k + 12 := by linarith
  have h1 : (28 : ℝ) ≤ (16 * (k : ℝ) + 12) ^ ((2 : ℝ) * k + 3 / 2) := by
    calc (28 : ℝ) ≤ 16 * k + 12 := hP
      _ = (16 * (k : ℝ) + 12) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : (1 : ℝ) ≤ Real.exp (43 / 4 * k + 11 / 2) := Real.one_le_exp (by positivity)
  unfold a0
  nlinarith

/-! ### Parameter bookkeeping -/

theorem numParam : NumParamStatement := by
  intro k d J T hk hT hd hJ2 hJ1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hNu : (zeroNu k d J : ℝ) = ((d : ℝ) + k + 1) + k * ((d : ℝ) + k + J + 1) := by
    simp [zeroNu]
  have hNm : (zeroNuMax k d J : ℝ) = (d : ℝ) + k + J + 1 := by simp [zeroNuMax]
  have hT2 : (k : ℝ) + 2 ≤ T := by nlinarith
  have hT3 : ((k : ℝ) + 1) ^ 2 + k ≤ T := by nlinarith
  have hkJ : (k : ℝ) * (2 * T) ≤ k * J := mul_le_mul_of_nonneg_left hJ2 hk0
  have hkJ' : (k : ℝ) * J ≤ k * (2 * T + 1) := mul_le_mul_of_nonneg_left hJ1 hk0
  have hkd : ((k : ℝ) + 1) * d ≤ (k + 1) * (2 * T) :=
    mul_le_mul_of_nonneg_left hd (by linarith)
  have hJ0 : (0 : ℝ) ≤ J := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hNu]; nlinarith [mul_nonneg hk0 hd0, mul_nonneg hk0 hk0]
  · rw [hNu]; nlinarith
  · rw [hNm]; linarith
  · rw [hNu]; nlinarith [mul_nonneg hk0 hd0, mul_nonneg hk0 hk0]

/-! ### The Jensen constant -/

private lemma four_nu_le (ν : ℕ) (hν : 80 ≤ ν) : 4 * (ν : ℝ) + 3 ≤ (3 / 2 : ℝ) ^ ν := by
  induction ν, hν using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have : (80 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    rw [pow_succ]
    nlinarith

private lemma exp_ten_le : Real.exp 10 ≤ 22027 := by
  have h : Real.exp 10 = Real.exp 1 ^ 10 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  calc Real.exp 1 ^ 10 ≤ (2.7182818286 : ℝ) ^ 10 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 10
    _ ≤ 22027 := by norm_num

theorem numJensen : NumJensenStatement := by
  intro k ν T hν hkT
  have hν' : (80 : ℝ) ≤ ν := by exact_mod_cast hν
  have hmax : max (2 * (k : ℝ) * T) (2 * ν) ≤ 2 * ν := max_le (by linarith) le_rfl
  have hexp : Real.exp (5 * max (2 * (k : ℝ) * T) (2 * ν)) ≤ 22027 ^ ν := by
    calc Real.exp (5 * max (2 * (k : ℝ) * T) (2 * ν)) ≤ Real.exp (10 * ν) :=
          Real.exp_le_exp.2 (by linarith)
      _ = Real.exp 10 ^ ν := by rw [mul_comm, Real.exp_nat_mul]
      _ ≤ 22027 ^ ν := pow_le_pow_left₀ (Real.exp_pos _).le exp_ten_le ν
  have hCa : zeroCa k ν T ≤ ν * 66081 ^ ν := by
    unfold zeroCa
    calc (ν : ℝ) * 3 ^ ν * Real.exp (5 * max (2 * (k : ℝ) * T) (2 * ν))
        ≤ ν * 3 ^ ν * 22027 ^ ν := by gcongr
      _ = ν * 66081 ^ ν := by
        rw [mul_assoc, ← mul_pow]; norm_num
  have h1 : (1 : ℝ) ≤ 66081 ^ ν := one_le_pow₀ (by norm_num)
  have h2 : 4 * zeroCa k ν T + 3 ≤ (2 : ℝ) ^ (17 * ν) := by
    calc 4 * zeroCa k ν T + 3 ≤ 4 * (ν * 66081 ^ ν) + 3 := by linarith
      _ ≤ (4 * ν + 3) * 66081 ^ ν := by nlinarith
      _ ≤ (3 / 2 : ℝ) ^ ν * 66081 ^ ν := by gcongr; exact four_nu_le ν hν
      _ = (99121.5 : ℝ) ^ ν := by rw [← mul_pow]; norm_num
      _ ≤ (131072 : ℝ) ^ ν := pow_le_pow_left₀ (by norm_num) (by norm_num) ν
      _ = (2 : ℝ) ^ (17 * ν) := by rw [pow_mul]; norm_num
  have hpos : 0 < 4 * zeroCa k ν T + 3 := by
    have : 0 ≤ zeroCa k ν T := by
      unfold zeroCa; positivity
    linarith
  calc Real.log (4 * zeroCa k ν T + 3) ≤ Real.log ((2 : ℝ) ^ (17 * ν)) :=
        Real.log_le_log hpos h2
    _ = 17 * (ν : ℝ) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring

/-! ### The constant `C_b` -/

private lemma a0_ten_div (k : ℕ) :
    10 / a0 k = Real.exp (-(Real.log (16 * k + 12) * (2 * k + 3 / 2) + (43 / 4 * k + 11 / 2))) := by
  have hP : (0 : ℝ) < 16 * k + 12 := by positivity
  unfold a0
  rw [Real.rpow_def_of_pos hP]
  have e : Real.exp (-(Real.log (16 * k + 12) * (2 * k + 3 / 2) + (43 / 4 * k + 11 / 2))) =
      (Real.exp (Real.log (16 * k + 12) * (2 * k + 3 / 2)) *
        Real.exp (43 / 4 * (k : ℝ) + 11 / 2))⁻¹ := by
    rw [Real.exp_neg, Real.exp_add]
  rw [e]
  have h1 := Real.exp_pos (Real.log (16 * k + 12) * (2 * k + 3 / 2))
  have h2 := Real.exp_pos (43 / 4 * (k : ℝ) + 11 / 2)
  generalize Real.exp (Real.log (16 * k + 12) * (2 * k + 3 / 2)) = A at *
  generalize Real.exp (43 / 4 * (k : ℝ) + 11 / 2) = B at *
  field_simp

/-- `C_b ≤ 2ν exp((21.5k+9)T + (4k+3) T log(16k+12))`. -/
theorem zeroCb_le (k d J : ℕ) (T : ℝ) (hk : 1 ≤ k) (hT : 10 * ((k : ℝ) + 1) ^ 2 ≤ T)
    (hd : (d : ℝ) ≤ 2 * T) (hJ2 : 2 * T ≤ J) (hJ1 : (J : ℝ) ≤ 2 * T + 1) :
    zeroCb k (zeroNu k d J) (zeroNuMax k d J) T ≤
      2 * (zeroNu k d J : ℝ) *
        Real.exp ((43 / 2 * k + 9) * T + (4 * k + 3) * T * Real.log (16 * k + 12)) := by
  obtain ⟨-, hν, hνm, -⟩ := numParam k d J T hk hT hd hJ2 hJ1
  unfold zeroCb
  generalize zeroNu k d J = ν at *
  generalize zeroNuMax k d J = νm at *
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hT0 : 0 < T := by nlinarith [sq_nonneg ((k : ℝ) + 1)]
  have hP1 : (1 : ℝ) ≤ 16 * k + 12 := by linarith
  have hMpos : 0 < ((k : ℝ) + 1) * 2 ^ (4 * k + 2) := by positivity
  have hM1 : 1 ≤ ((k : ℝ) + 1) * 2 ^ (4 * k + 2) := by
    have : (1 : ℝ) ≤ 2 ^ (4 * k + 2) := one_le_pow₀ (by norm_num)
    nlinarith
  have hlog2 := Real.log_two_lt_d9
  have hlogk : Real.log ((k : ℝ) + 1) ≤ Real.log 2 + ((k : ℝ) - 1) / 2 := by
    have h1 : Real.log ((k : ℝ) + 1) = Real.log 2 + Real.log (((k : ℝ) + 1) / 2) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1; ring
    have h2 := Real.log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 1) / 2 by positivity)
    linarith
  have hlogM : Real.log (((k : ℝ) + 1) * 2 ^ (4 * k + 2)) ≤ (35 / 2 * k + 7) / 5 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hlogM0 : 0 ≤ Real.log (((k : ℝ) + 1) * 2 ^ (4 * k + 2)) := Real.log_nonneg hM1
  have hM : (((k : ℝ) + 1) * 2 ^ (4 * k + 2)) ^ νm ≤ Real.exp ((35 / 2 * k + 7) * T) := by
    calc (((k : ℝ) + 1) * 2 ^ (4 * k + 2)) ^ νm
        = Real.exp (νm * Real.log (((k : ℝ) + 1) * 2 ^ (4 * k + 2))) := by
          rw [Real.exp_nat_mul, Real.exp_log hMpos]
      _ ≤ _ := by
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_right hνm hlogM0
        nlinarith
  have hmax : max 1 ((4 * (ν : ℝ) / T) ^ ν) ≤
      Real.exp ((4 * k + 3) * T * Real.log (16 * k + 12)) := by
    have hexp : Real.exp ((4 * k + 3) * T * Real.log (16 * k + 12)) =
        (16 * k + 12 : ℝ) ^ ((4 * k + 3) * T) := by
      rw [Real.rpow_def_of_pos (by positivity)]; ring_nf
    rw [hexp]
    refine max_le (Real.one_le_rpow hP1 (by positivity)) ?_
    have h1 : 4 * (ν : ℝ) / T ≤ 16 * k + 12 := by rw [div_le_iff₀ hT0]; nlinarith
    calc (4 * (ν : ℝ) / T) ^ ν ≤ (16 * k + 12 : ℝ) ^ ν :=
          pow_le_pow_left₀ (by positivity) h1 ν
      _ = (16 * k + 12 : ℝ) ^ (ν : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hP1 (by nlinarith)
  calc 2 * (ν : ℝ) * (((k : ℝ) + 1) * 2 ^ (4 * k + 2)) ^ νm * Real.exp ((4 * k + 2) * T) *
        max 1 ((4 * (ν : ℝ) / T) ^ ν)
      ≤ 2 * (ν : ℝ) * Real.exp ((35 / 2 * k + 7) * T) * Real.exp ((4 * k + 2) * T) *
        Real.exp ((4 * k + 3) * T * Real.log (16 * k + 12)) := by gcongr
    _ = _ := by
      rw [mul_assoc (2 * (ν : ℝ)), ← Real.exp_add, mul_assoc (2 * (ν : ℝ)), ← Real.exp_add]
      ring_nf

theorem numCb : NumCbStatement := by
  intro k d J T hk hT hd hJ2 hJ1
  have hCb := zeroCb_le k d J T hk hT hd hJ2 hJ1
  obtain ⟨-, hν, -, hν80⟩ := numParam k d J T hk hT hd hJ2 hJ1
  have hCb0 : 0 ≤ zeroCb k (zeroNu k d J) (zeroNuMax k d J) T := by
    unfold zeroCb
    have hT0 : 0 < T := by nlinarith [sq_nonneg ((k : ℝ) + 1)]
    positivity
  unfold zeroδ'
  rw [a0_ten_div]
  generalize zeroCb k (zeroNu k d J) (zeroNuMax k d J) T = Cb at *
  generalize zeroNu k d J = ν at *
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ,
      Z = Real.log (16 * k + 12) * (2 * k + 3 / 2) + (43 / 4 * k + 11 / 2) := ⟨_, rfl⟩
  rw [← hZ]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hT0 : 0 < T := by nlinarith [sq_nonneg ((k : ℝ) + 1)]
  have hlogP : 0 ≤ Real.log (16 * k + 12) := Real.log_nonneg (by linarith)
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  -- (A) `4 k ν ≤ e^T`
  have hA : 4 * (k : ℝ) * ν ≤ Real.exp T := by
    have h3 := Real.pow_div_factorial_le_exp T hT0.le 3
    norm_num [Nat.factorial] at h3
    have hT2 : 100 * ((k + 1 : ℝ) ^ 2) ^ 2 ≤ T ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hT 2
      nlinarith
    have hq : 24 * (k : ℝ) * (4 * k + 3) ≤ 100 * ((k + 1 : ℝ) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ((k : ℝ) - 1), mul_nonneg (sub_nonneg.2 hk') (sub_nonneg.2 hk')]
    have h4 : 4 * (k : ℝ) * ν ≤ 4 * k * ((4 * k + 3) * T) :=
      mul_le_mul_of_nonneg_left hν (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (hq.trans hT2) hT0.le]
  -- (D) `(10/a₀)^{J+1} ≤ exp (-(2 T Z))`
  have hD : Real.exp (-Z) ^ (J + 1) ≤ Real.exp (-(2 * T * Z)) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    push_cast
    nlinarith
  have hexp : Real.exp ((43 / 2 * k + 9) * T + (4 * k + 3) * T * Real.log (16 * k + 12)) *
      Real.exp (-(2 * T * Z)) = Real.exp (-(2 * T)) := by
    rw [← Real.exp_add]
    congr 1
    rw [hZ]; ring
  have hexp2 : Real.exp T * Real.exp (-(2 * T)) = Real.exp (-T) := by
    rw [← Real.exp_add]; congr 1; ring
  have hν0 : 0 ≤ (ν : ℝ) := Nat.cast_nonneg _
  calc 2 * (k : ℝ) * Cb * (1 / 5 * Real.exp (-Z) ^ (J + 1))
      ≤ 2 * (k : ℝ) * (2 * ν * Real.exp ((43 / 2 * k + 9) * T +
          (4 * k + 3) * T * Real.log (16 * k + 12))) * (1 / 5 * Real.exp (-(2 * T * Z))) := by
        gcongr
    _ = (4 * k * ν / 5) * (Real.exp ((43 / 2 * k + 9) * T +
          (4 * k + 3) * T * Real.log (16 * k + 12)) * Real.exp (-(2 * T * Z))) := by ring
    _ = (4 * k * ν / 5) * Real.exp (-(2 * T)) := by rw [hexp]
    _ ≤ (Real.exp T / 5) * Real.exp (-(2 * T)) := by gcongr
    _ = Real.exp (-T) / 5 := by rw [← hexp2]; ring
    _ ≤ Real.exp (-T) := by linarith [Real.exp_pos (-T)]

/-! ### The final inequality -/

theorem numFinal : NumFinalStatement := by
  intro k d J N₁ L x₀ δ hk hL hx₀ hT hd hJ2 hJ1 hN hδ0 hδ
  unfold zeroδ5 at hδ
  generalize zeroT k L x₀ = T at *
  have hCb := zeroCb_le k d J T hk hT hd hJ2 hJ1
  obtain ⟨-, hν, -, hν80⟩ := numParam k d J T hk hT hd hJ2 hJ1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hT0 : 0 < T := by nlinarith [sq_nonneg ((k : ℝ) + 1)]
  have hT40 : 40 ≤ T := by nlinarith
  have hkT : 0 ≤ (k : ℝ) * T := by positivity
  have hCb0 : 0 ≤ zeroCb k (zeroNu k d J) (zeroNuMax k d J) T := by
    unfold zeroCb; positivity
  generalize zeroCb k (zeroNu k d J) (zeroNuMax k d J) T = Cb at *
  generalize zeroNu k d J = ν at *
  have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ((k : ℝ) + 1) ^ 2 * (T + 1) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log (6 * x₀ + 6) := ⟨_, rfl⟩
  rw [← hl] at hδ
  have hδ' : δ ≤ Real.exp (-(1000 * B * l)) := by
    refine hδ.trans (le_of_eq ?_)
    congr 1; rw [hB]; ring
  have hx6 : 0 < 6 * x₀ + 6 := by linarith
  have hl1 : 1 ≤ l := by
    rw [hl, Real.le_log_iff_exp_le hx6]
    have := Real.exp_one_lt_d9
    linarith
  -- bounds on `B`
  have hq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by
    have := mul_nonneg (show (0 : ℝ) ≤ k by linarith) (show (0 : ℝ) ≤ k + 1 by linarith)
    linarith
  have hB1 : ((k : ℝ) + 1) * T ≤ B := by
    rw [hB]; linarith [mul_le_mul_of_nonneg_right hq hT0.le, sq_nonneg ((k : ℝ) + 1)]
  have hB1' : ((k : ℝ) + 1) ^ 2 * T ≤ B := by
    rw [hB]; linarith [sq_nonneg ((k : ℝ) + 1)]
  have hB3 : (k : ℝ) + 1 ≤ B := by
    linarith [mul_le_mul_of_nonneg_left hT40 (show (0 : ℝ) ≤ (k : ℝ) + 1 by linarith)]
  have hB2 : 1 ≤ B := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hBl : B ≤ B * l := by
    have := mul_le_mul_of_nonneg_left hl1 hB0
    linarith
  -- (i)
  have h1 : 4 * (N₁ : ℝ) ≤ Real.exp (276 * B) := by
    have h := Real.add_one_le_exp (4 * (17 * (4 * (k : ℝ) + 3) * T + 1))
    have h' : 4 * (17 * (4 * (k : ℝ) + 3) * T + 1) ≤ 276 * B := by linarith
    linarith [Real.exp_le_exp.2 h']
  -- (ii)
  have h2 : 11 / 5 * ((k : ℝ) + 1) * 3 ^ k * (2 * Real.exp 3) ≤ Real.exp (8 * B) := by
    have e2 : (5 : ℝ) ≤ Real.exp 2 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
      norm_num at this; linarith
    have e3 : (3 : ℝ) ^ k ≤ Real.exp (k * 2) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) k
    have e4 : 22 / 5 * ((k : ℝ) + 1) * 3 ^ k ≤ Real.exp 2 * Real.exp k * Real.exp (k * 2) := by
      have := Real.add_one_le_exp (k : ℝ)
      gcongr
      linarith
    calc 11 / 5 * ((k : ℝ) + 1) * 3 ^ k * (2 * Real.exp 3)
        = (22 / 5 * ((k : ℝ) + 1) * 3 ^ k) * Real.exp 3 := by ring
      _ ≤ (Real.exp 2 * Real.exp k * Real.exp (k * 2)) * Real.exp 3 := by gcongr
      _ = Real.exp (3 * k + 5) := by
        simp only [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (8 * B) := Real.exp_le_exp.2 (by linarith)
  -- (iii)
  have hlog : Real.log (16 * k + 12) ≤ 16 * k + 11 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 * k + 12 by positivity)
    linarith
  have h3 : Cb ≤ Real.exp (94 * B) := by
    have hc : (4 * (k : ℝ) + 3) * T * Real.log (16 * k + 12) ≤ 64 * B := by
      have a1 := mul_le_mul_of_nonneg_left hlog
        (show 0 ≤ (4 * (k : ℝ) + 3) * T by positivity)
      have a2 : (4 * (k : ℝ) + 3) * (16 * k + 11) ≤ 64 * ((k : ℝ) + 1) ^ 2 := by linarith
      have a3 := mul_le_mul_of_nonneg_right a2 hT0.le
      linarith
    have hc2 : (43 / 2 * (k : ℝ) + 9) * T + (4 * k + 3) * T * Real.log (16 * k + 12) +
        2 * ν ≤ 94 * B := by linarith
    have hν2 := Real.add_one_le_exp (2 * (ν : ℝ))
    calc Cb ≤ 2 * (ν : ℝ) * Real.exp ((43 / 2 * k + 9) * T +
          (4 * k + 3) * T * Real.log (16 * k + 12)) := hCb
      _ ≤ Real.exp (2 * ν) * Real.exp ((43 / 2 * k + 9) * T +
          (4 * k + 3) * T * Real.log (16 * k + 12)) := by gcongr; linarith
      _ = Real.exp ((43 / 2 * k + 9) * T + (4 * k + 3) * T * Real.log (16 * k + 12) +
          2 * ν) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.2 hc2
  -- (iv)
  have h5 : x₀ ^ N₁ ≤ Real.exp (69 * B * l) := by
    have hN' : (N₁ : ℝ) * l ≤ 69 * B * l := by
      have : (N₁ : ℝ) ≤ 69 * B := by linarith
      exact mul_le_mul_of_nonneg_right this (by linarith)
    calc x₀ ^ N₁ ≤ (6 * x₀ + 6) ^ N₁ := pow_le_pow_left₀ (by linarith) (by linarith) N₁
      _ = Real.exp (N₁ * l) := by
        rw [Real.exp_nat_mul, hl, Real.exp_log hx6]
      _ ≤ _ := Real.exp_le_exp.2 hN'
  have hBlb : 0 ≤ B * l := mul_nonneg hB0 (by linarith)
  refine ⟨?_, ?_⟩
  · calc 4 * (N₁ : ℝ) * (11 / 5 * ((k : ℝ) + 1) * 3 ^ k * (2 * Real.exp 3) * Cb * δ) * x₀ ^ N₁
        ≤ Real.exp (276 * B) * (Real.exp (8 * B) * Real.exp (94 * B) *
          Real.exp (-(1000 * B * l))) * Real.exp (69 * B * l) := by gcongr
      _ = Real.exp (276 * B + (8 * B + 94 * B + -(1000 * B * l)) + 69 * B * l) := by
        simp only [Real.exp_add]
      _ ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith
  · have e1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    calc 2 * Real.exp 3 * δ ≤ Real.exp 1 * Real.exp 3 * Real.exp (-(1000 * B * l)) := by
          gcongr
      _ = Real.exp (1 + 3 + -(1000 * B * l)) := by simp only [Real.exp_add]
      _ ≤ 1 := by rw [Real.exp_le_one_iff]; linarith

end Singmaster.SqrtLog
