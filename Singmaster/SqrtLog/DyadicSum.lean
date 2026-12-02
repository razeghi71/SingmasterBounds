/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Parameters

/-!
# Summation over the dyadic blocks

W §7 with the radius `r_M` of Lemma 7.2': the pairs with `√L < m < M₁` lie in the blocks
`[M_i, 2 M_i]`, `M_i = 2^i √L`, each of which has at most `3 L / r_{M_i}` of them. Since
`1 / r_M ≤ 4 a₀ / M + 1 / (c₂ (M L)^{1/3})`, the geometric sums give `3 (8 a₀ + 5 / c₂) √L`.
-/

namespace Singmaster.SqrtLog

theorem sum_aux_cube_root {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 3 ≤ y) : x ≤ y ^ ((1 : ℝ) / 3) := by
  calc x = (x ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
    _ ≤ y ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (by positivity) h (by norm_num)

theorem sum_aux_one_div_min {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 / min x y ≤ 1 / x + 1 / y := by
  rcases min_choice x y with h | h <;> rw [h]
  · have : 0 < 1 / y := by positivity
    linarith
  · have : 0 < 1 / x := by positivity
    linarith

/-- The reciprocal of the radius on the block `M_i = 2^i √L`. -/
theorem sum_aux_block (L : ℝ) (hL : 1 < L) (i : ℕ) :
    1 / rM L (2 ^ i * Real.sqrt L) ≤
      (4 * a0 2 * (1 / 2) ^ i + (1 / c2) * (4 / 5) ^ i) / Real.sqrt L := by
  set s := Real.sqrt L with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hLs : L = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hA : 0 < a0 2 := by linarith [a0_two_ge]
  have hc := c2_pos
  have hM : 0 < (2 : ℝ) ^ i * s := by positivity
  have h1 : 1 / (2 ^ i) ^ ((1 : ℝ) / 3) ≤ (4 / 5 : ℝ) ^ i * 1 := by
    have hp : (0 : ℝ) < ((2 : ℝ) ^ i) ^ ((1 : ℝ) / 3) := by positivity
    have : (5 / 4 : ℝ) ^ i ≤ ((2 : ℝ) ^ i) ^ ((1 : ℝ) / 3) := by
      apply sum_aux_cube_root (by positivity)
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) i
    rw [mul_one, div_le_iff₀ hp]
    calc (1 : ℝ) = (4 / 5 : ℝ) ^ i * (5 / 4) ^ i := by rw [← mul_pow]; norm_num
      _ ≤ (4 / 5 : ℝ) ^ i * ((2 : ℝ) ^ i) ^ ((1 : ℝ) / 3) := by gcongr
  have hy : c2 * (2 ^ i * s * L) ^ ((1 : ℝ) / 3) = c2 * ((2 ^ i) ^ ((1 : ℝ) / 3) * s) := by
    congr 1
    have : (2 : ℝ) ^ i * s * L = 2 ^ i * s ^ 3 := by rw [hLs]; ring
    rw [this, Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
  have hpos : 0 < c2 * (2 ^ i * s * L) ^ ((1 : ℝ) / 3) :=
    mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)
  unfold rM
  refine (sum_aux_one_div_min (by positivity) hpos).trans ?_
  rw [hy]
  have e1 : 1 / (2 ^ i * s / (4 * a0 2)) = 4 * a0 2 * (1 / 2) ^ i / s := by
    rw [one_div_pow]
    field_simp
  have e2 : 1 / (c2 * ((2 ^ i) ^ ((1 : ℝ) / 3) * s)) =
      (1 / c2) * (1 / (2 ^ i) ^ ((1 : ℝ) / 3)) / s := by
    field_simp
  rw [e1, e2, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hs0.le
  rw [mul_one] at h1
  have := mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr hc).le
  linarith

theorem sum_aux_cover (s m : ℝ) (h1 : s < m) (K : ℕ) (h2 : m < 2 ^ K * s) :
    ∃ i < K, 2 ^ i * s ≤ m ∧ m ≤ 2 * (2 ^ i * s) := by
  induction K with
  | zero => simp at h2; linarith
  | succ K ih =>
    by_cases h : m < 2 ^ K * s
    · obtain ⟨i, hi, h3⟩ := ih h
      exact ⟨i, by omega, h3⟩
    · push Not at h
      refine ⟨K, by omega, h, ?_⟩
      rw [pow_succ] at h2
      linarith

theorem sum_aux_geom (q : ℝ) (hq0 : 0 ≤ q) (hq : q < 1) (K : ℕ) :
    ∑ i ∈ Finset.range K, q ^ i ≤ 1 / (1 - q) := by
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := K) hq0 hq
  rwa [← Finset.range_eq_Ico, pow_zero] at this

theorem middle_card_le (t : ℕ) (L : ℝ) (hL : 1 < L)
    (hblock : ∀ M : ℝ, Real.sqrt L ≤ M → M ≤ mOne L →
      (((halfReps t).filter fun p => M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * M).card : ℝ) ≤
        3 * L / rM L M) :
    (((halfReps t).filter fun p => Real.sqrt L < (p.2 : ℝ) ∧ (p.2 : ℝ) < mOne L).card : ℝ) ≤
      3 * (8 * a0 2 + 5 / c2) * Real.sqrt L := by
  set s := Real.sqrt L with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hLs : L = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hA : 0 < a0 2 := by linarith [a0_two_ge]
  have hc := c2_pos
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (mOne L / s) (one_lt_two : (1 : ℝ) < 2)
  have hK' : mOne L < 2 ^ K * s := by rwa [div_lt_iff₀ hs0] at hK
  -- the blocks
  set S : ℕ → Finset (ℕ × ℕ) := fun i => (halfReps t).filter fun p =>
    2 ^ i * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * (2 ^ i * s) ∧ (p.2 : ℝ) < mOne L with hS
  have hsub : (halfReps t).filter (fun p => s < (p.2 : ℝ) ∧ (p.2 : ℝ) < mOne L) ⊆
      (Finset.range K).biUnion S := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hp1, hp2, hp3⟩ := hp
    obtain ⟨i, hi, h3, h4⟩ := sum_aux_cover s p.2 hp2 K (hp3.trans hK')
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
      Finset.mem_filter.mpr ⟨hp1, h3, h4, hp3⟩⟩
  have hblk : ∀ i : ℕ, ((S i).card : ℝ) ≤
      3 * s * (4 * a0 2 * (1 / 2) ^ i + (1 / c2) * (4 / 5) ^ i) := by
    intro i
    have hM : 0 < (2 : ℝ) ^ i * s := by positivity
    have hr := rM_pos (L := L) (by linarith) hM
    have hb := sum_aux_block L hL i
    have hfin : 3 * L / rM L (2 ^ i * s) ≤
        3 * s * (4 * a0 2 * (1 / 2) ^ i + (1 / c2) * (4 / 5) ^ i) := by
      have : 3 * L / rM L (2 ^ i * s) = 3 * L * (1 / rM L (2 ^ i * s)) := by ring
      rw [this]
      calc 3 * L * (1 / rM L (2 ^ i * s))
          ≤ 3 * L * ((4 * a0 2 * (1 / 2) ^ i + (1 / c2) * (4 / 5) ^ i) / s) := by gcongr
        _ = _ := by rw [hLs]; field_simp
    by_cases hle : 2 ^ i * s ≤ mOne L
    · refine le_trans ?_ hfin
      refine le_trans ?_ (hblock _ (by simpa using
        (mul_le_mul_of_nonneg_right (one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) : (1 : ℝ) ≤ 2 ^ i)
          hs0.le)) hle)
      have hsub2 : S i ⊆ (halfReps t).filter fun p =>
          2 ^ i * s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * (2 ^ i * s) := fun p hp => by
        rw [hS, Finset.mem_filter] at hp
        exact Finset.mem_filter.mpr ⟨hp.1, hp.2.1, hp.2.2.1⟩
      exact_mod_cast Finset.card_le_card hsub2
    · push Not at hle
      have : S i = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        rw [hS, Finset.mem_filter] at hp
        linarith [hp.2.1, hp.2.2.2]
      rw [this]
      simp only [Finset.card_empty, Nat.cast_zero]
      refine le_trans ?_ hfin
      exact div_nonneg (by linarith) hr.le
  have hcard : (((halfReps t).filter fun p => s < (p.2 : ℝ) ∧ (p.2 : ℝ) < mOne L).card : ℝ)
      ≤ ∑ i ∈ Finset.range K, ((S i).card : ℝ) := by
    have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    exact_mod_cast h1
  have hsum : ∑ i ∈ Finset.range K, ((S i).card : ℝ) ≤
      ∑ i ∈ Finset.range K, 3 * s * (4 * a0 2 * (1 / 2) ^ i + (1 / c2) * (4 / 5) ^ i) :=
    Finset.sum_le_sum fun i _ => hblk i
  have g1 := sum_aux_geom (1 / 2) (by norm_num) (by norm_num) K
  have g2 := sum_aux_geom (4 / 5) (by norm_num) (by norm_num) K
  have e : ∑ i ∈ Finset.range K, 3 * s * (4 * a0 2 * (1 / 2) ^ i + (1 / c2) * (4 / 5) ^ i) =
      3 * s * (4 * a0 2 * ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ i +
        (1 / c2) * ∑ i ∈ Finset.range K, (4 / 5 : ℝ) ^ i) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1' : ∑ i ∈ Finset.range K, (1 / 2 : ℝ) ^ i ≤ 2 := by
    refine g1.trans (le_of_eq ?_); norm_num
  have h2' : ∑ i ∈ Finset.range K, (4 / 5 : ℝ) ^ i ≤ 5 := by
    refine g2.trans (le_of_eq ?_); norm_num
  have hc1 : 0 < 1 / c2 := by positivity
  calc _ ≤ _ := hcard
    _ ≤ _ := hsum
    _ = _ := e
    _ ≤ 3 * s * (4 * a0 2 * 2 + (1 / c2) * 5) := by gcongr
    _ = _ := by field_simp; ring

end Singmaster.SqrtLog
