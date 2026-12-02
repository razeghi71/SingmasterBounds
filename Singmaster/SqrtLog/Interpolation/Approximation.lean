/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Interpolation.Properties
import Singmaster.SqrtLog.Interpolation.LogIdentity
import Singmaster.SqrtLog.Interpolation.Numeric

/-!
# Property (a'): `F` interpolates `n` at the integers of `S(t)`

For `(n, m)` with `C(n, m) = t`, `2m ≤ n`, `|m - x₀| ≤ x₀/2`, put `c = n - (m-1)/2`. By
`interp_log_identity`, `log c = g(m) + v*` with `v*` the sum of the series of `interpTerm`, and
`Φ_m(v*)` is its `N`-th partial sum. The iterates `v_K(m)` converge geometrically to every
approximate fixed point (`norm_iterSeq_sub_le`), so `|F(m) - n| = c |e^{v_K - v*} - 1|` is tiny.
-/

namespace Singmaster.SqrtLog

open Metric

theorem interp_q_le {ℓ : ℝ} {x₀ : ℕ} (hx : (1000 : ℝ) ≤ x₀) (hℓ : 100 * Real.log x₀ ≤ ℓ) :
    Real.exp (-ℓ / 20) ≤ 1 / (x₀ : ℝ) := by
  have hx0 : (0 : ℝ) < x₀ := by linarith
  have hl0 : 0 ≤ Real.log x₀ := Real.log_nonneg (by linarith)
  calc Real.exp (-ℓ / 20) ≤ Real.exp (-Real.log x₀) := Real.exp_le_exp.2 (by linarith)
    _ = 1 / (x₀ : ℝ) := by rw [Real.exp_neg, Real.exp_log hx0]; simp

/-- The complex coefficient `a_j(m) e^{-2jv}` at an integer `m` and `v = log c - g(m)`. -/
theorem interp_term_eq {lg : ℂ → ℂ} {L : ℝ} {n m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) {v : ℝ}
    (hval : lg (m : ℂ) = (Real.log (m.factorial) : ℂ)) (hc : 0 < interpC n m)
    (hlog : Real.log (interpC n m) = (L + Real.log (m.factorial : ℝ)) / m + v) :
    interpA L lg j (m : ℂ) * Complex.exp (-(2 * (j : ℂ)) * (v : ℂ)) =
      ((interpTerm n m j : ℝ) : ℂ) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hG : interpG L lg (m : ℂ) = (((L + Real.log (m.factorial : ℝ)) / m : ℝ) : ℂ) := by
    unfold interpG
    rw [hval]
    push_cast
    rfl
  have hP : powPoly j (m : ℂ) = ((interpPS j m : ℝ) : ℂ) := by
    rw [powPoly_nat]
    unfold interpPS
    push_cast
    rfl
  have hE : Complex.exp (-(2 * (j : ℂ)) * interpG L lg (m : ℂ)) *
      Complex.exp (-(2 * (j : ℂ)) * (v : ℂ)) = (((interpC n m ^ (2 * j))⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.exp_add, ← mul_add, hG, ← Complex.ofReal_add, ← hlog]
    have : -(2 * (j : ℂ)) * ((Real.log (interpC n m) : ℝ) : ℂ) =
        ((-(2 * (j : ℝ)) * Real.log (interpC n m) : ℝ) : ℂ) := by push_cast; ring
    have h2 : Real.exp (2 * (j : ℝ) * Real.log (interpC n m)) = interpC n m ^ (2 * j) := by
      have := Real.exp_nat_mul (Real.log (interpC n m)) (2 * j)
      rw [Real.exp_log hc] at this
      push_cast at this
      rw [← this]
    rw [this, ← Complex.ofReal_exp, neg_mul, Real.exp_neg, h2]
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  unfold interpA interpTerm
  rw [hP]
  have : ((interpPS j m : ℝ) : ℂ) * Complex.exp (-(2 * (j : ℂ)) * interpG L lg (m : ℂ)) /
      (2 * (j : ℂ) * (m : ℂ)) * Complex.exp (-(2 * (j : ℂ)) * (v : ℂ)) =
      ((interpPS j m : ℝ) : ℂ) / (2 * (j : ℂ) * (m : ℂ)) *
        (Complex.exp (-(2 * (j : ℂ)) * interpG L lg (m : ℂ)) *
          Complex.exp (-(2 * (j : ℂ)) * (v : ℂ))) := by ring
  rw [this, hE]
  have hjc : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  push_cast
  field_simp

/-- **(a')**. -/
theorem interp_approx {lg : ℂ → ℂ}
    (hlg : ∀ z : ℂ, 0 < z.re → 1 ≤ ‖z‖ → ‖lg z - stirlingSigma z‖ ≤ 1 / ‖z‖)
    (hval : ∀ m : ℕ, 1 ≤ m → lg (m : ℂ) = (Real.log (m.factorial) : ℂ))
    {L ℓ : ℝ} {x₀ N : ℕ} (hx : Real.exp 30 ≤ (x₀ : ℝ)) (hℓ : 100 * Real.log x₀ ≤ ℓ)
    (hL : L = ℓ * x₀) (hN : N = x₀ / 8 + ⌈ℓ ^ 2⌉₊) {n m t : ℕ} (hLt : L = Real.log t)
    (hnm : n.choose m = t)
    (h2 : 2 * m ≤ n) (hm : |(m : ℝ) - x₀| ≤ (x₀ : ℝ) / 2) :
    ‖interpF L lg N (100 * N) (m : ℂ) - (n : ℂ)‖ ≤ Real.exp (-ℓ ^ 3) := by
  have hx1000 : (1000 : ℝ) ≤ x₀ := interp_exp30_ge.trans hx
  have hlogx : (30 : ℝ) ≤ Real.log x₀ := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact hx
  have hℓ3 : (3000 : ℝ) ≤ ℓ := by linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hx0 : (0 : ℝ) < x₀ := by linarith
  have hm1 : (x₀ : ℝ) / 2 ≤ m := by have := (abs_le.1 hm).1; linarith
  have hm2 : (m : ℝ) ≤ 3 * x₀ / 2 := by have := (abs_le.1 hm).2; linarith
  have hm1' : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hm0 : (0 : ℝ) < m := by linarith
  have hmΩ : (m : ℂ) ∈ interpOmega x₀ := by
    refine ⟨?_, ?_⟩
    · simp only [Complex.natCast_re]; linarith
    · rw [Complex.norm_natCast]; linarith
  have hmΔ : (m : ℂ) ∈ closedBall (x₀ : ℂ) ((x₀ : ℝ) / 2) := by
    rw [mem_closedBall, dist_eq_norm]
    have : (m : ℂ) - (x₀ : ℂ) = (((m : ℝ) - x₀ : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact hm
  -- the sum estimate and parameters
  set q : ℝ := Real.exp (-ℓ / 20) with hqdef
  have hq : ∀ z ∈ interpOmega x₀, ∑ j ∈ Finset.Icc 1 N,
      2 * (j : ℝ) * Real.exp (2 * j) * ‖interpA L lg j z‖ ≤ q := by
    intro z hz
    rw [hN]
    exact interp_sum_le hlg hx hℓ hL hz
  have hqx : q ≤ 1 / (x₀ : ℝ) := interp_q_le hx1000 hℓ
  have hq4 : q ≤ 1 / 4 := by
    refine hqx.trans ?_
    rw [div_le_div_iff₀ hx0 (by norm_num)]; linarith
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by linarith
  -- the identity at the integer point
  obtain ⟨v, hlog', hv⟩ := interp_log_identity hm1' h2 hnm
  have hlog : Real.log (interpC n m) = (L + Real.log (m.factorial : ℝ)) / m + v := by
    rw [hLt]; exact hlog'
  have hcm : ((3 * m + 1 : ℝ)) / 2 ≤ interpC n m := by
    unfold interpC
    have : (2 * m : ℝ) ≤ n := by exact_mod_cast h2
    linarith
  have hc0 : 0 < interpC n m := by linarith
  have hρ : (m : ℝ) / (2 * interpC n m) ≤ 1 / 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hρ0 : 0 ≤ (m : ℝ) / (2 * interpC n m) := by positivity
  have hv0 : 0 ≤ v := by simpa using (hv 0).1
  have hvρ : v ≤ ((m : ℝ) / (2 * interpC n m)) ^ 2 := by simpa using (hv 0).2
  have hv1 : v ≤ 1 := by
    have : ((m : ℝ) / (2 * interpC n m)) ^ 2 ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ hρ0 hρ 2
    linarith
  set ε : ℝ := ((m : ℝ) / (2 * interpC n m)) ^ (2 * (N + 1)) with hεdef
  have hε1 : ε ≤ 1 / 9 := by
    have h1 : ε ≤ ((m : ℝ) / (2 * interpC n m)) ^ 2 :=
      pow_le_pow_of_le_one hρ0 (by linarith) (by omega)
    have : ((m : ℝ) / (2 * interpC n m)) ^ 2 ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ hρ0 hρ 2
    linarith
  have hε0 : 0 ≤ ε := by positivity
  -- Φ at v*
  have hΦ : interpPhi L lg N (m : ℂ) (v : ℂ) =
      ((∑ j ∈ Finset.Icc 1 N, interpTerm n m j : ℝ) : ℂ) := by
    unfold interpPhi
    push_cast
    refine Finset.sum_congr rfl fun j hj => ?_
    have := interp_term_eq (lg := lg) (L := L) (n := n) (m := m) (j := j) hm1'
      (Finset.mem_Icc.1 hj).1 (hval m hm1') hc0 hlog
    rw [← this]
  have hε : ‖interpPhi L lg N (m : ℂ) (v : ℂ) - (v : ℂ)‖ ≤ ε := by
    rw [hΦ, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 := (hv N).1
    have h2' := (hv N).2
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hvn : ‖(v : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv0]; exact hv1
  have hconv := norm_iterSeq_sub_le (a := fun j => interpA L lg j (m : ℂ)) (N := N) hq1
    (hq _ hmΩ) (w := (v : ℂ)) hvn hε (100 * N)
  rw [← interpIter_eq_iterSeq] at hconv
  have h1q : 1 / (1 - q) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hqK : q ^ (100 * N) ≤ q := by
    have hN1 : 1 ≤ 100 * N := by
      have : 1 ≤ x₀ / 8 := by
        rw [Nat.le_div_iff_mul_le (by norm_num)]
        have : (1000 : ℝ) ≤ x₀ := hx1000
        have : 1000 ≤ x₀ := by exact_mod_cast this
        omega
      omega
    exact pow_le_of_le_one hq0 hq1.le (by omega)
  set w := interpIter L lg N (100 * N) (m : ℂ) - (v : ℂ) with hw
  have hwb : ‖w‖ ≤ q ^ (100 * N) + 2 * ε := by
    refine hconv.trans ?_
    have : ε / (1 - q) ≤ 2 * ε := by
      rw [div_eq_mul_one_div]
      nlinarith
    have h3 : q ^ (100 * N) * ‖(v : ℂ)‖ ≤ q ^ (100 * N) := by
      have := pow_nonneg hq0 (100 * N)
      nlinarith
    linarith
  have hw1 : ‖w‖ ≤ 1 := by
    have : (0 : ℝ) ≤ 2 * ε := by linarith
    linarith
  -- bounds on c
  have hlogc : Real.log (interpC n m) = ((L + Real.log (m.factorial : ℝ)) / m) + v := hlog
  have hfac : 0 ≤ Real.log (m.factorial : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m))
  have hc1 : Real.exp (ℓ * x₀ / m) ≤ interpC n m := by
    calc Real.exp (ℓ * x₀ / m) ≤ Real.exp (Real.log (interpC n m)) := by
          refine Real.exp_le_exp.2 ?_
          rw [hlogc, ← hL]
          have : L / m ≤ (L + Real.log (m.factorial : ℝ)) / m :=
            div_le_div_of_nonneg_right (by linarith) hm0.le
          linarith
      _ = interpC n m := Real.exp_log hc0
  have hv9 : v ≤ 1 / 9 := by
    have : ((m : ℝ) / (2 * interpC n m)) ^ 2 ≤ (1 / 3) ^ 2 := pow_le_pow_left₀ hρ0 hρ 2
    linarith
  have hG : interpG L lg (m : ℂ) = (((L + Real.log (m.factorial : ℝ)) / m : ℝ) : ℂ) := by
    unfold interpG
    rw [hval m hm1']
    push_cast
    rfl
  have hc2 : interpC n m ≤ 3 * x₀ / 2 * Real.exp (2 * ℓ) := by
    have hg := interp_re_g_upper hlg hx1000 hℓ0 hL hmΔ
    rw [hG, Complex.ofReal_re, Complex.norm_natCast] at hg
    calc interpC n m = Real.exp (Real.log (interpC n m)) := (Real.exp_log hc0).symm
      _ ≤ Real.exp (2 * ℓ + Real.log m) := by
          refine Real.exp_le_exp.2 ?_
          rw [hlogc]
          linarith
      _ = m * Real.exp (2 * ℓ) := by rw [Real.exp_add, Real.exp_log hm0]; ring
      _ ≤ 3 * x₀ / 2 * Real.exp (2 * ℓ) := by gcongr
  -- the difference
  have hdiff : interpF L lg N (100 * N) (m : ℂ) - (n : ℂ) =
      ((interpC n m : ℝ) : ℂ) * (Complex.exp w - 1) := by
    have hn : (n : ℂ) = ((interpC n m : ℝ) : ℂ) + ((m : ℂ) - 1) / 2 := by
      unfold interpC; push_cast; ring
    have hexp : Complex.exp ((((L + Real.log (m.factorial : ℝ)) / m : ℝ) : ℂ) + (v : ℂ)) =
        ((interpC n m : ℝ) : ℂ) := by
      rw [← Complex.ofReal_add, ← hlog, ← Complex.ofReal_exp, Real.exp_log hc0]
    have hvK : interpIter L lg N (100 * N) (m : ℂ) = w + (v : ℂ) := by rw [hw]; ring
    unfold interpF
    rw [hG, hvK, hn]
    have : (((L + Real.log (m.factorial : ℝ)) / m : ℝ) : ℂ) + (w + (v : ℂ)) =
        ((((L + Real.log (m.factorial : ℝ)) / m : ℝ) : ℂ) + (v : ℂ)) + w := by ring
    rw [this, Complex.exp_add, hexp]
    ring
  have hexpw : ‖Complex.exp w - 1‖ ≤ 2 * ‖w‖ := Complex.norm_exp_sub_one_le hw1
  have hcn : ‖((interpC n m : ℝ) : ℂ)‖ = interpC n m := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
  have hN2 : ℓ ^ 2 ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    have := Nat.le_ceil (ℓ ^ 2)
    have h0 : (0 : ℝ) ≤ ((x₀ / 8 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hnum := interp_approx_numeric (ℓ := ℓ) (x₀ := x₀) (c := interpC n m) (m := m) (N := N)
    hx1000 hℓ hℓ3 hN2 hm1 hm2 hc1 hc2
  rw [hdiff, norm_mul, hcn]
  calc interpC n m * ‖Complex.exp w - 1‖ ≤ interpC n m * (2 * ‖w‖) := by gcongr
    _ ≤ interpC n m * (2 * (q ^ (100 * N) + 2 * ε)) := by gcongr
    _ = 2 * interpC n m * q ^ (100 * N) + 4 * interpC n m * ε := by ring
    _ ≤ Real.exp (-ℓ ^ 3) := hnum

end Singmaster.SqrtLog
