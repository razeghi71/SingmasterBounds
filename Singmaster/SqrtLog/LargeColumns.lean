/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Parameters
import Singmaster.LeftHalf

/-!
# W Lemma 7.1: at most two solutions with `m ≥ M₁`

For `t` with `log log t` large, at most two pairs `(n, m)` of the left half with `C(n, m) = t`
have `m ≥ M₁ = L / (log L)^{7/5}`, `L = log t`. From `MRSTT` with `ε = 1/30` (`2/3 + 1/30 = 7/10`).
-/

namespace Singmaster.SqrtLog

theorem lemma71_pow_le_choose {m n : ℕ} (h : m ≤ n) : n ^ m ≤ m ^ m * n.choose m := by
  have h1 : n ^ m * m.descFactorial m ≤ m ^ m * n.descFactorial m := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    have e1 : n ^ m = ∏ _i ∈ Finset.range m, n := by simp
    have e2 : m ^ m = ∏ _i ∈ Finset.range m, m := by simp
    rw [e1, e2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun i hi => ?_
    have hi' : i < m := Finset.mem_range.1 hi
    have : (n * (m - i) : ℤ) ≤ m * (n - i) := by nlinarith
    have h2 : ((n * (m - i) : ℕ) : ℤ) ≤ ((m * (n - i) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hi'.le, Nat.cast_sub (hi'.le.trans h)]
      exact this
    exact_mod_cast h2
  rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose] at h1
  have hf : 0 < m.factorial := Nat.factorial_pos m
  have : m.factorial * n ^ m ≤ m.factorial * (m ^ m * n.choose m) := by
    calc m.factorial * n ^ m = n ^ m * m.factorial := by ring
      _ ≤ m ^ m * (m.factorial * n.choose m) := h1
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left this hf

theorem lemma71_exp_le {L m n : ℝ} (hL : 1 < L) (hℓ : (73 : ℝ) ^ 50 ≤ Real.log L)
    (hm : mOne L ≤ m) (hm2 : m ≤ 2 * L) (hn1 : 1 ≤ n) (hmn : m * Real.log n ≤ m * Real.log m + L) :
    Real.exp (Real.log n ^ ((2 : ℝ) / 3 + 1 / 30)) ≤ m := by
  set ℓ := Real.log L with hℓdef
  have hℓ1 : 1 ≤ ℓ := le_trans (by norm_num) hℓ
  have hℓ0 : 0 < ℓ := by linarith
  set A := ℓ ^ ((7 : ℝ) / 5) with hA
  have hA0 : 0 < A := Real.rpow_pos_of_pos hℓ0 _
  have hℓA : ℓ ≤ A := by
    calc ℓ = ℓ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ A := Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
  have hL0 : 0 < L := by linarith
  have hM1 : mOne L = L / A := rfl
  have hM10 : 0 < mOne L := by rw [hM1]; positivity
  have hm0 : 0 < m := lt_of_lt_of_le hM10 hm
  have hLm : L / m ≤ A := by
    rw [div_le_iff₀ hm0]
    have := (div_le_iff₀ hA0).1 (show L / A ≤ m from hm)
    linarith
  have hlogn : Real.log n ≤ Real.log m + L / m := by
    have : Real.log n ≤ Real.log m + L / m := by
      rw [← sub_le_iff_le_add', le_div_iff₀ hm0]
      nlinarith
    exact this
  have hlogm_up : Real.log m ≤ 1 + ℓ := by
    have := Real.log_le_log hm0 hm2
    rw [Real.log_mul (by norm_num) hL0.ne'] at this
    have := Real.log_two_lt_d9
    linarith
  have hn3 : Real.log n ≤ 3 * A := by linarith
  have hn0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hup : Real.log n ^ ((2 : ℝ) / 3 + 1 / 30) ≤ 3 * ℓ ^ ((49 : ℝ) / 50) := by
    have e : (2 : ℝ) / 3 + 1 / 30 = 7 / 10 := by norm_num
    rw [e]
    calc Real.log n ^ ((7 : ℝ) / 10) ≤ (3 * A) ^ ((7 : ℝ) / 10) :=
          Real.rpow_le_rpow hn0 hn3 (by norm_num)
      _ = 3 ^ ((7 : ℝ) / 10) * A ^ ((7 : ℝ) / 10) := Real.mul_rpow (by norm_num) hA0.le
      _ ≤ 3 * ℓ ^ ((49 : ℝ) / 50) := by
        have h3 : (3 : ℝ) ^ ((7 : ℝ) / 10) ≤ 3 := by
          calc (3 : ℝ) ^ ((7 : ℝ) / 10) ≤ 3 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one _
        have h4 : A ^ ((7 : ℝ) / 10) = ℓ ^ ((49 : ℝ) / 50) := by
          rw [hA, ← Real.rpow_mul hℓ0.le]; norm_num
        rw [h4]
        exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hℓ0.le _)
  have hlow : ℓ - 7 / 5 * Real.log ℓ ≤ Real.log m := by
    have := Real.log_le_log hM10 hm
    rw [hM1, Real.log_div hL0.ne' hA0.ne', hA, Real.log_rpow hℓ0] at this
    linarith
  have hlog : Real.log ℓ ≤ ℓ ^ ((1 : ℝ) / 50) / (1 / 50) :=
    Real.log_le_rpow_div hℓ0.le (by norm_num)
  have hsplit : ℓ = ℓ ^ ((49 : ℝ) / 50) * ℓ ^ ((1 : ℝ) / 50) := by
    rw [← Real.rpow_add hℓ0]; norm_num
  have hpow1 : ℓ ^ ((1 : ℝ) / 50) ≤ ℓ ^ ((49 : ℝ) / 50) :=
    Real.rpow_le_rpow_of_exponent_le hℓ1 (by norm_num)
  have hbig : (73 : ℝ) ≤ ℓ ^ ((1 : ℝ) / 50) := by
    calc (73 : ℝ) = ((73 : ℝ) ^ 50) ^ ((1 : ℝ) / 50) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ ℓ ^ ((1 : ℝ) / 50) := Real.rpow_le_rpow (by positivity) hℓ (by norm_num)
  have hq : 0 < ℓ ^ ((49 : ℝ) / 50) := Real.rpow_pos_of_pos hℓ0 _
  have hfin : 3 * ℓ ^ ((49 : ℝ) / 50) ≤ Real.log m := by
    have : 3 * ℓ ^ ((49 : ℝ) / 50) + 7 / 5 * (ℓ ^ ((1 : ℝ) / 50) / (1 / 50)) ≤ ℓ := by
      nlinarith
    nlinarith
  calc Real.exp (Real.log n ^ ((2 : ℝ) / 3 + 1 / 30)) ≤ Real.exp (Real.log m) :=
        Real.exp_le_exp.2 (hup.trans hfin)
    _ = m := Real.exp_log hm0

/-- **W Lemma 7.1.** Proof: for `(n, m)` with `2m ≤ n`, `C(n, m) = t`, one has
`(n/m)^m ≤ t` (W (1.4)), so `m log 2 ≤ L` and `log n ≤ log m + L/m`. If `m ≥ M₁` this gives
`log m ≤ log L + 1` and `log n ≤ log m + (log L)^{7/5} ≤ 2 (log L)^{7/5}`, while
`log m ≥ log L - (7/5) log log L`. So `(log n)^{7/10} ≤ 2 (log L)^{49/50} ≤ log m` once `log L`
is large, i.e. `exp ((log n)^{2/3 + 1/30}) ≤ m`; also `t ≥ t₁(1/30)` once `log log t` is large. -/
theorem large_m_count (hI : MRSTT) : ∃ Λ : ℝ, ∀ t : ℕ, 2 ≤ t → Λ ≤ Real.log (Real.log t) →
    ((halfReps t).filter fun p => mOne (Real.log t) ≤ (p.2 : ℝ)).card ≤ 2 := by
  obtain ⟨t₁, ht₁⟩ := hI (1 / 30) (by norm_num) (by norm_num)
  refine ⟨max (t₁ : ℝ) ((73 : ℝ) ^ 50), fun t ht hΛ => ?_⟩
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hL0 : 0 < Real.log t := Real.log_pos (by linarith)
  have hℓ : (73 : ℝ) ^ 50 ≤ Real.log (Real.log t) := (le_max_right _ _).trans hΛ
  have hL1 : 1 < Real.log t :=
    (Real.log_pos_iff hL0.le).1 (lt_of_lt_of_le (by positivity) hℓ)
  have ht1 : t₁ ≤ t := by
    have h1 : Real.log (Real.log t) ≤ Real.log t := Real.log_le_self hL0.le
    have h2 : Real.log t ≤ t := Real.log_le_self (by linarith)
    have : (t₁ : ℝ) ≤ t := ((le_max_left _ _).trans hΛ).trans (h1.trans h2)
    exact_mod_cast this
  have hfin : ((halfReps t : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).Finite := Finset.finite_toSet _
  have hsub : (((halfReps t).filter fun p => mOne (Real.log t) ≤ (p.2 : ℝ) :
      Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ⊆
      {p : ℕ × ℕ | p.1.choose p.2 = t ∧
        Real.exp (Real.log p.1 ^ ((2 : ℝ) / 3 + 1 / 30)) ≤ p.2 ∧ 2 * p.2 ≤ p.1} := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_filter, mem_halfReps ht] at hp
    obtain ⟨⟨hc, h2⟩, hm⟩ := hp
    refine ⟨hc, ?_, h2⟩
    have hM0 : 0 < mOne (Real.log t) := by
      unfold mOne
      have : 0 < Real.log (Real.log t) := lt_of_lt_of_le (by positivity) hℓ
      positivity
    have hm0 : 0 < (p.2 : ℝ) := lt_of_lt_of_le hM0 hm
    have hmpos : 0 < p.2 := by exact_mod_cast hm0
    have hn2 : (2 : ℝ) * p.2 ≤ p.1 := by exact_mod_cast h2
    have hmn : p.2 ≤ p.1 := by omega
    have hpow : (p.1 : ℝ) ^ p.2 ≤ (p.2 : ℝ) ^ p.2 * t := by
      have := lemma71_pow_le_choose hmn
      rw [hc] at this
      exact_mod_cast this
    have hlog : (p.2 : ℝ) * Real.log p.1 ≤ p.2 * Real.log p.2 + Real.log t := by
      have hn0 : (0 : ℝ) < p.1 := by linarith
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
    have hm2 : (p.2 : ℝ) ≤ 2 * Real.log t := by
      have h2t : 2 ^ p.2 ≤ t := by
        have := two_pow_le_choose h2
        rwa [hc] at this
      have h2R : (2 : ℝ) ^ p.2 ≤ t := by exact_mod_cast h2t
      have := Real.log_le_log (by positivity) h2R
      rw [Real.log_pow] at this
      have := Real.log_two_gt_d9
      nlinarith
    have hm1 : (1 : ℝ) ≤ p.2 := by exact_mod_cast hmpos
    exact lemma71_exp_le hL1 hℓ hm hm2 (by linarith) hlog
  calc _ = ((((halfReps t).filter fun p => mOne (Real.log t) ≤ (p.2 : ℝ) :
        Finset (ℕ × ℕ)) : Set (ℕ × ℕ))).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ _ := Set.ncard_le_ncard hsub (hfin.subset fun p hp => by
          rw [Finset.mem_coe, mem_halfReps ht]; exact ⟨hp.1, hp.2.2⟩)
    _ ≤ 2 := ht₁ t ht1

end Singmaster.SqrtLog
