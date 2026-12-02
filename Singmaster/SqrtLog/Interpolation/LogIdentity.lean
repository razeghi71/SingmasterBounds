/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Interpolation.Defs

/-!
# The logarithmic identity for the interpolating function

For `t = C(n,m)` and `c = n - (m-1)/2`, `log c = (log t + log m!)/m + v` where
`v = ∑_{j ≥ 1} interpTerm n m j`, with explicit two-sided tail bounds
(W Proposition 3.1, first display and (3.1)).
-/

namespace Singmaster.SqrtLog

open Finset

lemma interpId_c_ge {n m : ℕ} (_hm : 1 ≤ m) (h2 : 2 * m ≤ n) :
    ((3 : ℝ) * m + 1) / 2 ≤ interpC n m := by
  have h : (2 * m : ℝ) ≤ n := by exact_mod_cast h2
  unfold interpC
  linarith

lemma interpId_abs_y {m i : ℕ} (hi : i < m) :
    |(i : ℝ) - ((m : ℝ) - 1) / 2| ≤ ((m : ℝ) - 1) / 2 := by
  have h : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [abs_le]
  constructor <;> linarith

lemma interpId_x_lt {n m i : ℕ} (hm : 1 ≤ m) (h2 : 2 * m ≤ n) (hi : i < m) :
    |((i : ℝ) - ((m : ℝ) - 1) / 2) / interpC n m| ≤ 1 / 3 := by
  have hc := interpId_c_ge hm h2
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcpos : 0 < interpC n m := by linarith
  rw [abs_div, abs_of_pos hcpos, div_le_iff₀ hcpos]
  have := interpId_abs_y hi
  linarith

lemma interpId_reflect {m i : ℕ} (hi : i < m) :
    (((m - 1 - i : ℕ) : ℝ) - ((m : ℝ) - 1) / 2) = -((i : ℝ) - ((m : ℝ) - 1) / 2) := by
  have h : i ≤ m - 1 := by omega
  have hm : 1 ≤ m := by omega
  rw [Nat.cast_sub h, Nat.cast_sub hm]
  push_cast
  ring

/-- The sum of logs of the factors, written around `c`. -/
lemma interpId_log_prod {n m t : ℕ} (hm : 1 ≤ m) (h2 : 2 * m ≤ n) (h : n.choose m = t) :
    Real.log t + Real.log (m.factorial : ℝ) =
      m * Real.log (interpC n m) +
        (∑ i ∈ range m, Real.log (1 - (((i : ℝ) - ((m : ℝ) - 1) / 2) / interpC n m) ^ 2)) / 2 := by
  have hc := interpId_c_ge hm h2
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcpos : 0 < interpC n m := by linarith
  have hmn : m ≤ n := by omega
  have ht : 0 < t := by rw [← h]; exact Nat.choose_pos hmn
  have hprod : (t : ℝ) * (m.factorial : ℝ) = ∏ i ∈ range m, (interpC n m - ((i : ℝ) -
      ((m : ℝ) - 1) / 2)) := by
    have := Nat.descFactorial_eq_factorial_mul_choose n m
    rw [Nat.descFactorial_eq_prod_range, h] at this
    have h' : ((∏ i ∈ range m, (n - i) : ℕ) : ℝ) = ((m.factorial * t : ℕ) : ℝ) := by
      rw [this]
    rw [Nat.cast_prod, Nat.cast_mul] at h'
    rw [mul_comm, ← h']
    refine prod_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    rw [Nat.cast_sub (by omega)]
    unfold interpC
    ring
  set c := interpC n m with hcdef
  set y : ℕ → ℝ := fun i => (i : ℝ) - ((m : ℝ) - 1) / 2 with hy
  have hxlt : ∀ i ∈ range m, |y i / c| ≤ 1 / 3 := fun i hi =>
    interpId_x_lt hm h2 (mem_range.mp hi)
  have h1m : ∀ i ∈ range m, 0 < 1 - y i / c := fun i hi => by
    have := (abs_le.mp (hxlt i hi)).2
    linarith
  have h1p : ∀ i ∈ range m, 0 < 1 + y i / c := fun i hi => by
    have := (abs_le.mp (hxlt i hi)).1
    linarith
  have hfac : ∀ i ∈ range m, c - y i = c * (1 - y i / c) := fun i _ => by
    field_simp
  have hL : Real.log t + Real.log (m.factorial : ℝ) =
      ∑ i ∈ range m, Real.log (c - y i) := by
    rw [← Real.log_mul (by positivity) (by positivity), hprod,
      Real.log_prod (fun i hi => by rw [hfac i hi]; exact (mul_pos hcpos (h1m i hi)).ne')]
  have hsplit : ∑ i ∈ range m, Real.log (c - y i) =
      m * Real.log c + ∑ i ∈ range m, Real.log (1 - y i / c) := by
    rw [sum_congr rfl fun i hi => by
      rw [hfac i hi, Real.log_mul hcpos.ne' (h1m i hi).ne']]
    rw [sum_add_distrib]
    simp
  have hsym : ∑ i ∈ range m, Real.log (1 - y i / c) = ∑ i ∈ range m, Real.log (1 + y i / c) := by
    rw [← sum_range_reflect (fun i => Real.log (1 + y i / c)) m]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have := interpId_reflect hi'
    simp only [hy]
    rw [this]
    ring_nf
  have hpair : 2 * ∑ i ∈ range m, Real.log (1 - y i / c) =
      ∑ i ∈ range m, Real.log (1 - (y i / c) ^ 2) := by
    rw [two_mul]
    nth_rewrite 2 [hsym]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← Real.log_mul (h1m i hi).ne' (h1p i hi).ne']
    congr 1
    ring
  rw [hL, hsplit, ← hpair]
  ring

/-- Bound on the power sums. -/
lemma interpId_ps_le {m : ℕ} (j : ℕ) :
    interpPS j m ≤ m * ((m : ℝ) / 2) ^ (2 * j) := by
  unfold interpPS
  have : ∀ i ∈ range m, ((i : ℝ) - ((m : ℝ) - 1) / 2) ^ (2 * j) ≤ ((m : ℝ) / 2) ^ (2 * j) := by
    intro i hi
    have hi' := mem_range.mp hi
    have h1 := interpId_abs_y hi'
    have h2 : |(i : ℝ) - ((m : ℝ) - 1) / 2| ≤ (m : ℝ) / 2 := by linarith
    calc ((i : ℝ) - ((m : ℝ) - 1) / 2) ^ (2 * j)
        = |(i : ℝ) - ((m : ℝ) - 1) / 2| ^ (2 * j) := (Even.pow_abs ⟨j, by ring⟩ _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h2 _
  calc _ ≤ ∑ _i ∈ range m, ((m : ℝ) / 2) ^ (2 * j) := sum_le_sum this
    _ = _ := by simp

lemma interpId_term_nonneg {n m : ℕ} (hm : 1 ≤ m) (h2 : 2 * m ≤ n) (j : ℕ) :
    0 ≤ interpTerm n m j := by
  unfold interpTerm interpPS
  have hc := interpId_c_ge hm h2
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcpos : 0 < interpC n m := by linarith
  have h1 : 0 ≤ ∑ i ∈ range m, ((i : ℝ) - ((m : ℝ) - 1) / 2) ^ (2 * j) :=
    sum_nonneg fun i _ => Even.pow_nonneg ⟨j, by ring⟩ _
  positivity

lemma interpId_term_le {n m : ℕ} (hm : 1 ≤ m) (h2 : 2 * m ≤ n) (j : ℕ) (hj : 1 ≤ j) :
    interpTerm n m j ≤ ((m : ℝ) / (2 * interpC n m)) ^ (2 * j) / 2 := by
  have hc := interpId_c_ge hm h2
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hcpos : 0 < interpC n m := by linarith
  unfold interpTerm
  rw [div_le_iff₀ (by positivity)]
  have hps := interpId_ps_le (m := m) j
  have hr : ((m : ℝ) / (2 * interpC n m)) ^ (2 * j) * (2 * interpC n m) ^ (2 * j) =
      (m : ℝ) ^ (2 * j) := by
    rw [← mul_pow, div_mul_cancel₀ _ (by positivity)]
  have hq : 0 ≤ ((m : ℝ) / (2 * interpC n m)) ^ (2 * j) := by positivity
  have hmain : ((m : ℝ) / (2 * interpC n m)) ^ (2 * j) / 2 * (2 * j * m * interpC n m ^ (2 * j))
      = j * m * ((m : ℝ) / (2 * interpC n m)) ^ (2 * j) * interpC n m ^ (2 * j) := by ring
  rw [hmain]
  have h3 : m * ((m : ℝ) / 2) ^ (2 * j) = m * ((m : ℝ) / (2 * interpC n m)) ^ (2 * j) *
      interpC n m ^ (2 * j) := by
    rw [div_pow, div_pow, mul_pow]
    field_simp
  have h4 : 0 ≤ (m : ℝ) * ((m : ℝ) / (2 * interpC n m)) ^ (2 * j) * interpC n m ^ (2 * j) := by
    positivity
  calc interpPS j m ≤ m * ((m : ℝ) / 2) ^ (2 * j) := hps
    _ = m * ((m : ℝ) / (2 * interpC n m)) ^ (2 * j) * interpC n m ^ (2 * j) := h3
    _ ≤ j * (m * ((m : ℝ) / (2 * interpC n m)) ^ (2 * j) * interpC n m ^ (2 * j)) := by
        nlinarith
    _ = _ := by ring

lemma interpId_rho_le {n m : ℕ} (hm : 1 ≤ m) (h2 : 2 * m ≤ n) :
    ((m : ℝ) / (2 * interpC n m)) ^ 2 ≤ 1 / 9 := by
  have hc := interpId_c_ge hm h2
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcpos : 0 < interpC n m := by linarith
  have h0 : 0 ≤ (m : ℝ) / (2 * interpC n m) := by positivity
  have : (m : ℝ) / (2 * interpC n m) ≤ 1 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  nlinarith

theorem interp_log_identity {n m t : ℕ} (hm : 1 ≤ m) (h2 : 2 * m ≤ n) (h : n.choose m = t) :
    ∃ v : ℝ, Real.log (interpC n m) = (Real.log t + Real.log (m.factorial : ℝ)) / m + v ∧
      ∀ N : ℕ, 0 ≤ v - ∑ j ∈ Finset.Icc 1 N, interpTerm n m j ∧
        v - ∑ j ∈ Finset.Icc 1 N, interpTerm n m j ≤
          ((m : ℝ) / (2 * interpC n m)) ^ (2 * (N + 1)) := by
  have hc := interpId_c_ge hm h2
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcpos : 0 < interpC n m := by linarith
  set c := interpC n m with hcdef
  set y : ℕ → ℝ := fun i => (i : ℝ) - ((m : ℝ) - 1) / 2 with hy
  have hlog : Real.log t + Real.log (m.factorial : ℝ) =
      m * Real.log c + (∑ i ∈ range m, Real.log (1 - (y i / c) ^ 2)) / 2 :=
    interpId_log_prod hm h2 h
  -- series for the sum of logs
  have hsum : HasSum (fun k : ℕ => ∑ i ∈ range m, ((y i / c) ^ 2) ^ (k + 1) / (k + 1))
      (-∑ i ∈ range m, Real.log (1 - (y i / c) ^ 2)) := by
    rw [← sum_neg_distrib]
    refine hasSum_sum fun i hi => ?_
    refine Real.hasSum_pow_div_log_of_abs_lt_one ?_
    have h1 := interpId_x_lt hm h2 (mem_range.mp hi)
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [abs_nonneg (y i / c)]
  have hterm : ∀ k : ℕ, interpTerm n m (k + 1) =
      (1 / (2 * m)) * ∑ i ∈ range m, ((y i / c) ^ 2) ^ (k + 1) / (k + 1) := by
    intro k
    have e : interpPS (k + 1) m = ∑ i ∈ range m, y i ^ (2 * (k + 1)) := rfl
    change interpPS (k + 1) m / (2 * ((k + 1 : ℕ) : ℝ) * m * c ^ (2 * (k + 1))) = _
    rw [e]
    have h0 : ∑ i ∈ range m, ((y i / c) ^ 2) ^ (k + 1) =
        (∑ i ∈ range m, y i ^ (2 * (k + 1))) / c ^ (2 * (k + 1)) := by
      rw [sum_div]
      exact sum_congr rfl fun i _ => by rw [← pow_mul, div_pow]
    have h1 : ∑ i ∈ range m, ((y i / c) ^ 2) ^ (k + 1) / ((k : ℝ) + 1) =
        (∑ i ∈ range m, y i ^ (2 * (k + 1))) / (c ^ (2 * (k + 1)) * ((k : ℝ) + 1)) := by
      rw [← sum_div, h0, div_div]
    rw [h1]
    push_cast
    field_simp
  have hV : HasSum (fun k : ℕ => interpTerm n m (k + 1))
      ((1 / (2 * m)) * (-∑ i ∈ range m, Real.log (1 - (y i / c) ^ 2))) := by
    simp_rw [hterm]
    exact hsum.mul_left _
  set v := (1 / (2 * (m : ℝ))) * (-∑ i ∈ range m, Real.log (1 - (y i / c) ^ 2)) with hvdef
  refine ⟨v, ?_, ?_⟩
  · have hm0 : (m : ℝ) ≠ 0 := by positivity
    rw [hlog, hvdef]
    field_simp
    ring
  · intro N
    have hIcc : ∀ N : ℕ, ∑ j ∈ Icc 1 N, interpTerm n m j =
        ∑ k ∈ range N, interpTerm n m (k + 1) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
    rw [hIcc N]
    have hsplit := hV.summable.sum_add_tsum_nat_add N
    rw [hV.tsum_eq] at hsplit
    have hsub : v - ∑ k ∈ range N, interpTerm n m (k + 1) =
        ∑' k, interpTerm n m (k + N + 1) := by
      rw [← hsplit]
      ring
    rw [hsub]
    set r := (m : ℝ) / (2 * c) with hr
    have hρ : r ^ 2 ≤ 1 / 9 := interpId_rho_le hm h2
    have hρ0 : 0 ≤ r ^ 2 := sq_nonneg _
    have hbound : ∀ k : ℕ, interpTerm n m (k + N + 1) ≤ (r ^ 2) ^ (k + N + 1) / 2 := by
      intro k
      have : interpTerm n m (k + N + 1) ≤ r ^ (2 * (k + N + 1)) / 2 :=
        interpId_term_le hm h2 (k + N + 1) (by omega)
      rwa [pow_mul] at this
    have hgeom : HasSum (fun k : ℕ => (r ^ 2) ^ (k + N + 1) / 2)
        ((r ^ 2) ^ (N + 1) / (1 - r ^ 2) / 2) := by
      have := (hasSum_geometric_of_lt_one hρ0 (by linarith)).mul_left ((r ^ 2) ^ (N + 1) / 2)
      convert this using 1
      · ext k
        rw [show k + N + 1 = N + 1 + k by ring, pow_add]
        ring
      · ring
    have hsum2 : Summable (fun k : ℕ => interpTerm n m (k + N + 1)) := by
      have := (summable_nat_add_iff N).mpr hV.summable
      exact this
    refine ⟨tsum_nonneg fun k => interpId_term_nonneg hm h2 _, ?_⟩
    have hle := hasSum_le hbound hsum2.hasSum hgeom
    refine hle.trans ?_
    rw [← pow_mul]
    have hq : 0 ≤ r ^ (2 * (N + 1)) := by positivity
    rw [div_div, div_le_iff₀ (by nlinarith)]
    nlinarith [mul_nonneg hq (show 0 ≤ 1 - 2 * r ^ 2 by linarith)]

end Singmaster.SqrtLog
