/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Interpolation.Defs

/-!
# Bernoulli polynomial estimates

Proposition 3.1' sums `N = ⌊x₀/8⌋ + ⌈ℓ²⌉` terms, so the degrees of the Bernoulli polynomials are
not bounded by `π |z|` as in W Lemma 2.2(b). This file proves bounds valid in every degree:

* `abs_bernoulli_le`: `|B_i| ≤ 4 i! / (2π)^i` (Euler's formula for `ζ(2s)`);
* `norm_bernC_le`: `|B_p(y)| ≤ 4 p! (2π)^{-p} e^{2π|y|}`, and `norm_bernC_le_pow`:
  `|B_p(y)| ≤ 8 |y|^p` if `p ≤ π |y|` (W Lemma 2.2(b));
* `norm_powPoly_le_small`, `norm_powPoly_le_big`: the resulting bounds for `P_{2j}`;
* `powPoly_nat`: `P_{2j}(m) = ∑_{i<m} (i - (m-1)/2)^{2j}` (W Lemma 2.2(a)).
-/

namespace Singmaster.SqrtLog

open Finset

/-- `|B_i| ≤ 4 i! / (2π)^i`. -/
theorem abs_bernoulli_le (i : ℕ) :
    |(bernoulli i : ℝ)| ≤ 4 * (i.factorial : ℝ) / (2 * Real.pi) ^ i := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hpow : (0 : ℝ) < (2 * Real.pi) ^ i := by positivity
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk0 : k ≠ 0 := hk.ne'
      have hz := hasSum_zeta_nat hk0
      have hz2 := hasSum_zeta_two
      have hle : (∑' n : ℕ, 1 / (n : ℝ) ^ (2 * k)) ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
        refine hz.summable.tsum_le_tsum (fun n => ?_) hz2.summable
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [zero_pow (show 2 * k ≠ 0 by lia)]
        · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          have : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * k) := pow_le_pow_right₀ h1 (by lia)
          exact one_div_le_one_div_of_le (by positivity) this
      rw [hz.tsum_eq, hz2.tsum_eq] at hle
      have hsq : Real.pi ^ 2 / 6 ≤ 2 := by nlinarith [Real.pi_lt_d2]
      have hfac : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
      have hpk : (0 : ℝ) < Real.pi ^ (2 * k) := by positivity
      have h2k : (0 : ℝ) < (2 : ℝ) ^ (2 * k - 1) := by positivity
      have hD : (0 : ℝ) < (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) := by positivity
      have hpp : (2 * Real.pi) ^ (2 * k) = 2 * ((2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k)) := by
        have e : 2 * k = (2 * k - 1) + 1 := by lia
        rw [mul_pow, ← mul_assoc, ← pow_succ', ← e]
      set S : ℝ := (-1 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) *
            bernoulli (2 * k) / (2 * k).factorial with hSdef
      have hS0 : 0 ≤ S := by
        rw [← hz.tsum_eq]; exact tsum_nonneg (fun n => by positivity)
      have hS : S = (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k) * |(bernoulli (2 * k) : ℝ)| /
          (2 * k).factorial := by
        rw [← abs_of_nonneg hS0, hSdef, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow,
          abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_two, abs_of_pos hpi, Nat.abs_cast]
      have hB : |(bernoulli (2 * k) : ℝ)| = S * (2 * k).factorial /
          ((2 : ℝ) ^ (2 * k - 1) * Real.pi ^ (2 * k)) := by
        rw [hS]; field_simp
      rw [hB, hpp, div_le_div_iff₀ hD (by positivity)]
      have : S * (2 * k).factorial ≤ 2 * (2 * k).factorial := by
        exact mul_le_mul_of_nonneg_right (by linarith) hfac.le
      nlinarith [mul_pos hD hfac]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [mul_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, mul_one]
      rw [bernoulli_one]
      have : |((-1 / 2 : ℚ) : ℝ)| = 1 / 2 := by
        push_cast; rw [abs_div]; simp
      rw [this, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    · rw [bernoulli_eq_zero_of_odd (by exact ⟨k, rfl⟩) (by lia)]
      simp only [Rat.cast_zero, abs_zero]
      positivity

theorem interpB_bernC_eq (p : ℕ) (y : ℂ) :
    bernC p y = ∑ i ∈ range (p + 1),
      ((bernoulli i : ℚ) : ℂ) * (p.choose i : ℂ) * y ^ (p - i) := by
  unfold bernC
  rw [Polynomial.bernoulli, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.aeval_monomial]
  simp

theorem interpB_term_norm (p i : ℕ) (y : ℂ) :
    ‖((bernoulli i : ℚ) : ℂ) * (p.choose i : ℂ) * y ^ (p - i)‖ =
      |(bernoulli i : ℝ)| * (p.choose i : ℝ) * ‖y‖ ^ (p - i) := by
  have : ‖((bernoulli i : ℚ) : ℂ)‖ = |(bernoulli i : ℝ)| := by
    rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
  rw [norm_mul, norm_mul, norm_pow, this, Complex.norm_natCast]

theorem interpB_term_a (p i : ℕ) (hi : i ≤ p) (y : ℂ) :
    |(bernoulli i : ℝ)| * (p.choose i : ℝ) * ‖y‖ ^ (p - i) ≤
      4 * (p.factorial : ℝ) / (2 * Real.pi) ^ p *
        ((2 * Real.pi * ‖y‖) ^ (p - i) / ((p - i).factorial : ℝ)) := by
  have h1 := abs_bernoulli_le i
  have hc : (p.factorial : ℝ) = (p.choose i : ℝ) * i.factorial * (p - i).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi).symm
  have hpow : (2 * Real.pi) ^ p = (2 * Real.pi) ^ i * (2 * Real.pi) ^ (p - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi]
  have hpi := Real.pi_pos
  calc _ ≤ 4 * (i.factorial : ℝ) / (2 * Real.pi) ^ i * (p.choose i : ℝ) * ‖y‖ ^ (p - i) := by
        gcongr
    _ = _ := by
        rw [hc, hpow, mul_pow (2 * Real.pi) ‖y‖ (p - i)]
        have : ((p - i).factorial : ℝ) ≠ 0 := by positivity
        have : (2 * Real.pi) ^ i ≠ 0 := by positivity
        have : (2 * Real.pi) ^ (p - i) ≠ 0 := by positivity
        field_simp

/-- `|B_p(y)| ≤ 4 p! (2π)^{-p} e^{2π|y|}`. -/
theorem norm_bernC_le (p : ℕ) (y : ℂ) :
    ‖bernC p y‖ ≤ 4 * (p.factorial : ℝ) / (2 * Real.pi) ^ p * Real.exp (2 * Real.pi * ‖y‖) := by
  have hpi := Real.pi_pos
  set g : ℕ → ℝ := fun q => (2 * Real.pi * ‖y‖) ^ q / (q.factorial : ℝ) with hg
  have hrefl : ∑ i ∈ range (p + 1), g (p - i) = ∑ q ∈ range (p + 1), g q := by
    simpa using Finset.sum_range_reflect g (p + 1)
  rw [interpB_bernC_eq]
  calc _ ≤ ∑ i ∈ range (p + 1),
        ‖((bernoulli i : ℚ) : ℂ) * (p.choose i : ℂ) * y ^ (p - i)‖ := norm_sum_le _ _
    _ = ∑ i ∈ range (p + 1), |(bernoulli i : ℝ)| * (p.choose i : ℝ) * ‖y‖ ^ (p - i) :=
        Finset.sum_congr rfl fun i _ => interpB_term_norm p i y
    _ ≤ ∑ i ∈ range (p + 1), 4 * (p.factorial : ℝ) / (2 * Real.pi) ^ p * g (p - i) :=
        Finset.sum_le_sum fun i hi =>
          interpB_term_a p i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) y
    _ = 4 * (p.factorial : ℝ) / (2 * Real.pi) ^ p * ∑ q ∈ range (p + 1), g q := by
        rw [← Finset.mul_sum, hrefl]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.sum_le_exp_of_nonneg (by positivity) (p + 1)) (by positivity)

theorem interpB_term_b (p i : ℕ) (hi : i ≤ p) (y : ℂ) (h : (p : ℝ) ≤ Real.pi * ‖y‖) :
    |(bernoulli i : ℝ)| * (p.choose i : ℝ) * ‖y‖ ^ (p - i) ≤
      4 * ‖y‖ ^ p * (1 / 2) ^ i := by
  have h1 := abs_bernoulli_le i
  have hpi := Real.pi_pos
  have hch : (p.choose i : ℝ) * i.factorial ≤ (Real.pi * ‖y‖) ^ i := by
    calc _ = (p.descFactorial i : ℝ) := by
          rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
      _ ≤ (p : ℝ) ^ i := by exact_mod_cast Nat.descFactorial_le_pow p i
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h i
  calc _ ≤ 4 * (i.factorial : ℝ) / (2 * Real.pi) ^ i * (p.choose i : ℝ) * ‖y‖ ^ (p - i) := by
        gcongr
    _ = 4 * ((p.choose i : ℝ) * i.factorial) / (2 * Real.pi) ^ i * ‖y‖ ^ (p - i) := by ring
    _ ≤ 4 * (Real.pi * ‖y‖) ^ i / (2 * Real.pi) ^ i * ‖y‖ ^ (p - i) := by gcongr
    _ = 4 * ‖y‖ ^ p * (1 / 2) ^ i := by
        have : ‖y‖ ^ p = ‖y‖ ^ i * ‖y‖ ^ (p - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
        rw [this]
        simp only [mul_pow]
        rw [one_div, inv_pow]
        have : (Real.pi : ℝ) ^ i ≠ 0 := by positivity
        have : (2 : ℝ) ^ i ≠ 0 := by positivity
        field_simp

/-- `|B_p(y)| ≤ 8 |y|^p` for `p ≤ π |y|` (W Lemma 2.2(b)). -/
theorem norm_bernC_le_pow (p : ℕ) (y : ℂ) (h : (p : ℝ) ≤ Real.pi * ‖y‖) :
    ‖bernC p y‖ ≤ 8 * ‖y‖ ^ p := by
  rw [interpB_bernC_eq]
  calc _ ≤ ∑ i ∈ range (p + 1),
        ‖((bernoulli i : ℚ) : ℂ) * (p.choose i : ℂ) * y ^ (p - i)‖ := norm_sum_le _ _
    _ = ∑ i ∈ range (p + 1), |(bernoulli i : ℝ)| * (p.choose i : ℝ) * ‖y‖ ^ (p - i) :=
        Finset.sum_congr rfl fun i _ => interpB_term_norm p i y
    _ ≤ ∑ i ∈ range (p + 1), 4 * ‖y‖ ^ p * (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum fun i hi =>
          interpB_term_b p i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) y h
    _ = 4 * ‖y‖ ^ p * ∑ i ∈ range (p + 1), (1 / 2 : ℝ) ^ i := by rw [← Finset.mul_sum]
    _ ≤ 4 * ‖y‖ ^ p * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = _ := by ring

theorem interpB_bernC_one_add (p : ℕ) (x : ℂ) :
    bernC p (1 + x) = bernC p x + p * x ^ (p - 1) := by
  have h2 := congr(Polynomial.aeval x $(Polynomial.bernoulli_comp_one_add_X p))
  simpa [bernC, Polynomial.aeval_comp] using h2

theorem interpB_bernC_telescope (p m : ℕ) (a : ℂ) :
    bernC p (a + m) - bernC p a = ∑ i ∈ range m, (p : ℂ) * (a + i) ^ (p - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have : a + ((m + 1 : ℕ) : ℂ) = 1 + (a + m) := by push_cast; ring
    rw [this, interpB_bernC_one_add]
    ring

theorem powPoly_nat (j m : ℕ) : powPoly j (m : ℂ) =
    ∑ i ∈ Finset.range m, ((i : ℂ) - ((m : ℂ) - 1) / 2) ^ (2 * j) := by
  have h : ((m : ℂ) + 1) / 2 = (1 - m) / 2 + m := by ring
  have hp : ((2 * j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by lia)
  unfold powPoly
  rw [h, interpB_bernC_telescope, ← Finset.mul_sum, mul_div_cancel_left₀ _ hp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_sub_cancel]
  congr 1
  ring

theorem interpB_differentiable_bernC (p : ℕ) : Differentiable ℂ (bernC p) := by
  have : bernC p = fun y => ((Polynomial.bernoulli p).map (algebraMap ℚ ℂ)).eval y := by
    ext y; simp [bernC, Polynomial.aeval_def, Polynomial.eval_map]
  rw [this]
  exact Polynomial.differentiable _

theorem differentiable_powPoly (j : ℕ) : Differentiable ℂ (powPoly j) := by
  have h1 := interpB_differentiable_bernC (2 * j + 1)
  unfold powPoly
  fun_prop

theorem interpB_norm_half_add (z : ℂ) : ‖(z + 1) / 2‖ ≤ (‖z‖ + 1) / 2 := by
  rw [norm_div]
  have : ‖z + 1‖ ≤ ‖z‖ + 1 := by simpa using norm_add_le z 1
  simp only [Complex.norm_ofNat]
  linarith

theorem interpB_norm_half_sub (z : ℂ) : ‖(1 - z) / 2‖ ≤ (‖z‖ + 1) / 2 := by
  rw [norm_div]
  have : ‖1 - z‖ ≤ 1 + ‖z‖ := by simpa using norm_sub_le 1 z
  simp only [Complex.norm_ofNat]
  linarith

/-- `|P_{2j}(z)| ≤ 16 |z|^{2j+1}` when `2j + 1 ≤ π |(1 ± z)/2|`. -/
theorem norm_powPoly_le_small (j : ℕ) (z : ℂ) (hz : 1 ≤ ‖z‖)
    (h1 : ((2 * j + 1 : ℕ) : ℝ) ≤ Real.pi * ‖(z + 1) / 2‖)
    (h2 : ((2 * j + 1 : ℕ) : ℝ) ≤ Real.pi * ‖(1 - z) / 2‖) :
    ‖powPoly j z‖ ≤ 16 * ‖z‖ ^ (2 * j + 1) := by
  have hp : (1 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hy1 : ‖(z + 1) / 2‖ ≤ ‖z‖ := (interpB_norm_half_add z).trans (by linarith)
  have hy2 : ‖(1 - z) / 2‖ ≤ ‖z‖ := (interpB_norm_half_sub z).trans (by linarith)
  have b1 := (norm_bernC_le_pow _ _ h1).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy1 _) (by norm_num))
  have b2 := (norm_bernC_le_pow _ _ h2).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy2 _) (by norm_num))
  have hzp : 0 ≤ ‖z‖ ^ (2 * j + 1) := by positivity
  unfold powPoly
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by linarith)]
  calc _ ≤ ‖bernC (2 * j + 1) ((z + 1) / 2)‖ + ‖bernC (2 * j + 1) ((1 - z) / 2)‖ :=
        norm_sub_le _ _
    _ ≤ 16 * ‖z‖ ^ (2 * j + 1) := by linarith
    _ ≤ _ := by nlinarith

/-- `|P_{2j}(z)| ≤ 8 (2j)! (2π)^{-2j-1} e^{π(|z|+1)}` for every `j`. -/
theorem norm_powPoly_le_big (j : ℕ) (z : ℂ) :
    ‖powPoly j z‖ ≤
      8 * ((2 * j).factorial : ℝ) / (2 * Real.pi) ^ (2 * j + 1) *
        Real.exp (Real.pi * (‖z‖ + 1)) := by
  have hpi := Real.pi_pos
  have hp : (1 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hC : 0 ≤ 4 * ((2 * j + 1).factorial : ℝ) / (2 * Real.pi) ^ (2 * j + 1) := by positivity
  have hE : ∀ y : ℂ, ‖y‖ ≤ (‖z‖ + 1) / 2 → ‖bernC (2 * j + 1) y‖ ≤
      4 * ((2 * j + 1).factorial : ℝ) / (2 * Real.pi) ^ (2 * j + 1) *
        Real.exp (Real.pi * (‖z‖ + 1)) := fun y hy =>
    (norm_bernC_le _ _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC)
  have b1 := hE _ (interpB_norm_half_add z)
  have b2 := hE _ (interpB_norm_half_sub z)
  have hf : ((2 * j + 1).factorial : ℝ) = ((2 * j + 1 : ℕ) : ℝ) * (2 * j).factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  unfold powPoly
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by linarith)]
  calc _ ≤ ‖bernC (2 * j + 1) ((z + 1) / 2)‖ + ‖bernC (2 * j + 1) ((1 - z) / 2)‖ :=
        norm_sub_le _ _
    _ ≤ _ := add_le_add b1 b2
    _ = _ := by rw [hf]; ring

end Singmaster.SqrtLog
