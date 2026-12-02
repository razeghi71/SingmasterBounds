/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Parameters

/-!
# From windows to a dyadic block

W proof of Theorem 1.3, (7.3): if every window `|m - x₀| ≤ r` centred at an integer
`x₀ ∈ [M, 2M]` contains at most `B` pairs of `S(t)`, then `[M, 2M]` contains at most
`3 (M/r) B` pairs.
-/

namespace Singmaster.SqrtLog

/-- Let `p = ⌊r⌋ ≥ r/2`. Assign `(n, m)` with `M ≤ m ≤ 2M` to the window centred at
`⌈M⌉ + i p`, `i = ⌊(m - ⌈M⌉)/p⌋`: the centre is an integer in `[M, 2M]` at distance `< p ≤ r`
from `m`, and at most `M/p + 1 ≤ 2M/r + 1 ≤ 3M/r` centres occur (`r ≤ M`). -/
theorem block_card_le (t : ℕ) (M r B : ℝ) (hM : 0 < M) (hr2 : 2 ≤ r) (hrM : r ≤ M)
    (hB : 0 ≤ B)
    (hwin : ∀ x₀ : ℕ, M ≤ (x₀ : ℝ) → (x₀ : ℝ) ≤ 2 * M →
      (((halfReps t).filter fun p => |(p.2 : ℝ) - x₀| ≤ r).card : ℝ) ≤ B) :
    (((halfReps t).filter fun p => M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * M).card : ℝ) ≤
      3 * M / r * B := by
  classical
  set c : ℕ := ⌈M⌉₊ with hc
  set p : ℕ := ⌊r⌋₊ with hp
  set P := (halfReps t).filter fun q => M ≤ (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ 2 * M with hP
  have hr1 : r - 1 < (p : ℝ) := Nat.sub_one_lt_floor r
  have hple : (p : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hp2 : r / 2 ≤ (p : ℝ) := by linarith
  have hppos : (0 : ℝ) < p := by linarith
  have hp0 : 0 < p := by exact_mod_cast hppos
  have hcM : M ≤ (c : ℝ) := Nat.le_ceil M
  have hcM' : (c : ℝ) < M + 1 := Nat.ceil_lt_add_one hM.le
  let f : ℕ × ℕ → ℕ := fun q => (q.2 - c) / p
  have hcq : ∀ q ∈ P, c ≤ q.2 := by
    intro q hq
    rw [hP, Finset.mem_filter] at hq
    exact Nat.ceil_le.2 hq.2.1
  -- fibres lie in windows
  have hfib : ∀ a ∈ P.image f, ((P.filter fun q => f q = a).card : ℝ) ≤ B := by
    intro a ha
    obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.1 ha
    have hq0' := hq0
    rw [hP, Finset.mem_filter] at hq0'
    have hc0 := hcq q0 hq0
    have hle : f q0 * p ≤ q0.2 - c := Nat.div_mul_le_self _ _
    have hcen_le : c + f q0 * p ≤ q0.2 := by omega
    have h1 : M ≤ ((c + f q0 * p : ℕ) : ℝ) := by
      push_cast; have : (0 : ℝ) ≤ (f q0 : ℝ) * p := by positivity
      linarith
    have h2 : ((c + f q0 * p : ℕ) : ℝ) ≤ 2 * M := by
      have : ((c + f q0 * p : ℕ) : ℝ) ≤ (q0.2 : ℝ) := by exact_mod_cast hcen_le
      linarith [hq0'.2.2]
    refine le_trans ?_ (hwin _ h1 h2)
    have hsub : (P.filter fun q => f q = f q0) ⊆
        (halfReps t).filter fun q => |(q.2 : ℝ) - ((c + f q0 * p : ℕ) : ℝ)| ≤ r := by
      intro q hq
      rw [Finset.mem_filter] at hq
      have hqP := hq.1
      rw [hP, Finset.mem_filter] at hqP
      rw [Finset.mem_filter]
      refine ⟨hqP.1, ?_⟩
      have hcq' := hcq q hq.1
      have hfq : (q.2 - c) / p = f q0 := hq.2
      have hlt : q.2 - c < (f q0 + 1) * p := by
        have h3 : (q.2 - c) / p < f q0 + 1 := by omega
        exact (Nat.div_lt_iff_lt_mul hp0).1 h3
      have hge : f q0 * p ≤ q.2 - c := by
        rw [← hfq]; exact Nat.div_mul_le_self _ _
      have hA : ((c + f q0 * p : ℕ) : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast (by omega)
      have hB' : (q.2 : ℝ) < ((c + f q0 * p : ℕ) : ℝ) + p := by
        have : q.2 < c + f q0 * p + p := by
          have : (f q0 + 1) * p = f q0 * p + p := by ring
          omega
        exact_mod_cast this
      rw [abs_le]
      constructor <;> linarith
    exact_mod_cast Finset.card_le_card hsub
  -- number of occurring indices
  have himg : P.image f ⊆ Finset.range (⌊M / p⌋₊ + 1) := by
    intro a ha
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
    have hq' := hq
    rw [hP, Finset.mem_filter] at hq'
    have hc0 := hcq q hq
    have hle : f q * p ≤ q.2 - c := Nat.div_mul_le_self _ _
    have h1 : (f q : ℝ) * p ≤ M := by
      have : ((f q * p : ℕ) : ℝ) ≤ ((q.2 - c : ℕ) : ℝ) := by exact_mod_cast hle
      rw [Nat.cast_sub hc0] at this
      push_cast at this
      linarith [hq'.2.2]
    have h2 : (f q : ℝ) ≤ M / p := by rw [le_div_iff₀ hppos]; exact h1
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.le_floor h2
  have hcard : ((P.image f).card : ℝ) ≤ 3 * M / r := by
    have h1 : (P.image f).card ≤ ⌊M / p⌋₊ + 1 :=
      (Finset.card_le_card himg).trans (by simp)
    have h2 : ((⌊M / p⌋₊ : ℕ) : ℝ) ≤ M / p := Nat.floor_le (by positivity)
    have h3 : M / p ≤ 2 * M / r := by
      rw [div_le_div_iff₀ hppos (by linarith)]
      nlinarith
    have h4 : 1 ≤ M / r := by rw [le_div_iff₀ (by linarith)]; linarith
    have h5 : ((P.image f).card : ℝ) ≤ ⌊M / p⌋₊ + 1 := by exact_mod_cast h1
    have h6 : 3 * M / r = 2 * M / r + M / r := by ring
    have h7 : 2 * M / r = 2 * (M / r) := by ring
    linarith
  calc (P.card : ℝ) = ∑ a ∈ P.image f, ((P.filter fun q => f q = a).card : ℝ) := by
        rw [← Nat.cast_sum, ← Finset.card_eq_sum_card_image f P]
    _ ≤ ∑ _a ∈ P.image f, B := Finset.sum_le_sum hfib
    _ = ((P.image f).card : ℝ) * B := by simp
    _ ≤ 3 * M / r * B := mul_le_mul_of_nonneg_right hcard hB

end Singmaster.SqrtLog
