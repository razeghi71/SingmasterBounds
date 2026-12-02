/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.WindowLemma
import Singmaster.SqrtLog.LargeColumns
import Singmaster.SqrtLog.WindowCover
import Singmaster.SqrtLog.DyadicSum

/-!
# Assembly of the bound `N t ≤ C (log t) ^ (1/2)`

The proof of Whitmore's Theorem 1.3 (hexagon:2611.00106, §7) with `k = 2` and the modified
window lemma. Let `L = log t`, `M₀ = √L`, `M₁ = L / (log L) ^ (7/5)`, and split the left-half
occurrences `(n, m)` of `t` by the column `m`:

* `m ≤ M₀`: at most `√L` of them, one per column;
* `M₀ < m < M₁`: the window lemma (`window_card`, Lemma 7.2'), the covering of a dyadic block by
  windows (`block_card_le`, W (7.3)) and the sum over the dyadic blocks (`middle_card_le`) give
  `C₁ √L`;
* `m ≥ M₁`: at most two, by W Lemma 7.1 (`large_m_count`), which is where `MRSTT` enters.

With `N t ≤ 2 |halfReps t|` this proves the bound once `log log t` is large; for the finitely many
remaining `t` Singmaster's bound `N t ≤ 2 log₂ t` is used.

`N_le_sqrt_log_of` takes `MRSTT` and the three analytic statements of
`Singmaster.SqrtLog.Statements` as hypotheses; `Singmaster.Main` supplies all four.
-/

namespace Singmaster.SqrtLog

/-- **`N t ≪ (log t) ^ (1/2)`** from `MRSTT` and the analytic components. -/
theorem N_le_sqrt_log_of (hM : MRSTT) (hI : InterpolatingStatement) (hC : CurveStatement)
    (hZ : ZeroEstimateStatement) :
    ∃ C : ℝ, ∀ t : ℕ, 2 ≤ t → (N t : ℝ) ≤ C * Real.sqrt (Real.log t) := by
  obtain ⟨Λw, hw⟩ := window_card hI hC hZ
  obtain ⟨Λ7, h7⟩ := large_m_count hM
  obtain ⟨Λr, hr⟩ := param_rM_ge
  set Λ0 : ℝ := max (max Λw Λ7) (max Λr 1) with hΛ0
  have hΛw : Λw ≤ Λ0 := by simp [hΛ0]
  have hΛ7 : Λ7 ≤ Λ0 := by simp [hΛ0]
  have hΛr : Λr ≤ Λ0 := by simp [hΛ0]
  have hΛ1 : (1 : ℝ) ≤ Λ0 := by simp [hΛ0]
  set C1 : ℝ := 3 * (8 * a0 2 + 5 / c2) with hC1
  have large : ∀ t : ℕ, 2 ≤ t → Real.exp (Real.exp Λ0) ≤ t →
      (N t : ℝ) ≤ (2 * (1 + C1) + 4) * Real.sqrt (Real.log t) := by
    intro t ht hlarge
    have h1 : Real.exp Λ0 ≤ Real.log t := by
      have := Real.log_le_log (Real.exp_pos _) hlarge
      rwa [Real.log_exp] at this
    have hlog : Λ0 ≤ Real.log (Real.log t) := by
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hL : 1 < Real.log t := by
      have : Real.exp 1 ≤ Real.exp Λ0 := Real.exp_le_exp.2 hΛ1
      linarith [Real.add_one_le_exp 1]
    have hLreg : RegimeL Λ0 (Real.log t) := ⟨hL, hlog⟩
    have hsq1 : 1 ≤ Real.sqrt (Real.log t) := Real.one_le_sqrt.2 hL.le
    have hblock : ∀ M : ℝ, Real.sqrt (Real.log t) ≤ M → M ≤ mOne (Real.log t) →
        (((halfReps t).filter fun p => M ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 * M).card : ℝ) ≤
          3 * Real.log t / rM (Real.log t) M := by
      intro M hM1 hM2
      have hMpos : 0 < M := lt_of_lt_of_le (by linarith) hM1
      have hRM : RegimeM Λ0 (Real.log t) M := ⟨hLreg, hM1, hM2⟩
      have hr2 : 2 ≤ rM (Real.log t) M := hr _ M (hRM.mono hΛr)
      have hwin : ∀ x₀ : ℕ, M ≤ (x₀ : ℝ) → (x₀ : ℝ) ≤ 2 * M →
          (((halfReps t).filter fun p => |(p.2 : ℝ) - x₀| ≤ rM (Real.log t) M).card : ℝ) ≤
            Real.log t / M := fun x₀ h1 h2 => hw t ht M x₀ ⟨hRM.mono hΛw, h1, h2⟩
      have := block_card_le t M (rM (Real.log t) M) (Real.log t / M) hMpos hr2
        (rM_le_self hMpos.le) (div_nonneg (by linarith) hMpos.le) hwin
      calc _ ≤ 3 * M / rM (Real.log t) M * (Real.log t / M) := this
        _ = 3 * Real.log t / rM (Real.log t) M := by field_simp
    set A := (halfReps t).filter fun p => (p.2 : ℝ) ≤ Real.sqrt (Real.log t) with hA
    set B := (halfReps t).filter fun p =>
      Real.sqrt (Real.log t) < (p.2 : ℝ) ∧ (p.2 : ℝ) < mOne (Real.log t) with hB
    set Cc := (halfReps t).filter fun p => mOne (Real.log t) ≤ (p.2 : ℝ) with hCc
    have hsub : halfReps t ⊆ A ∪ B ∪ Cc := by
      intro p hp
      simp only [hA, hB, hCc, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : (p.2 : ℝ) ≤ Real.sqrt (Real.log t)
      · exact Or.inl (Or.inl ⟨hp, h1⟩)
      · by_cases h2 : (p.2 : ℝ) < mOne (Real.log t)
        · exact Or.inl (Or.inr ⟨hp, lt_of_not_ge h1, h2⟩)
        · exact Or.inr ⟨hp, not_lt.1 h2⟩
    have hcard : (halfReps t).card ≤ A.card + B.card + Cc.card :=
      (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hAc : (A.card : ℝ) ≤ Real.sqrt (Real.log t) := by
      have himg : A.image Prod.snd ⊆ Finset.Icc 1 ⌊Real.sqrt (Real.log t)⌋₊ := by
        intro k hk
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
        rw [hA, Finset.mem_filter, mem_halfReps ht] at hp
        obtain ⟨hk0, -⟩ := pos_lt_of_choose_eq ht hp.1.1
        exact Finset.mem_Icc.2 ⟨hk0, Nat.le_floor hp.2⟩
      have hinj : Set.InjOn Prod.snd (A : Set (ℕ × ℕ)) :=
        (halfReps_injOn_snd ht).mono fun p hp => (Finset.mem_filter.1 hp).1
      calc (A.card : ℝ) = ((A.image Prod.snd).card : ℝ) := by
            rw [Finset.card_image_of_injOn hinj]
        _ ≤ ((Finset.Icc 1 ⌊Real.sqrt (Real.log t)⌋₊).card : ℝ) := by
            exact_mod_cast Finset.card_le_card himg
        _ = ⌊Real.sqrt (Real.log t)⌋₊ := by simp
        _ ≤ Real.sqrt (Real.log t) := Nat.floor_le (Real.sqrt_nonneg _)
    have hBc : (B.card : ℝ) ≤ C1 * Real.sqrt (Real.log t) :=
      middle_card_le t (Real.log t) hL hblock
    have hCc2 : Cc.card ≤ 2 := h7 t ht (hΛ7.trans hlog)
    have hCc2' : (Cc.card : ℝ) ≤ 2 := by exact_mod_cast hCc2
    have hcard' : ((halfReps t).card : ℝ) ≤ A.card + B.card + Cc.card := by exact_mod_cast hcard
    have hN : (N t : ℝ) ≤ 2 * (halfReps t).card := by
      exact_mod_cast N_le_two_mul_card_halfReps ht
    nlinarith
  refine ⟨max (2 * (1 + C1) + 4) (2 * (Nat.log 2 ⌈Real.exp (Real.exp Λ0)⌉₊ : ℝ) /
    Real.sqrt (Real.log 2)), fun t ht => ?_⟩
  by_cases hbig : ⌈Real.exp (Real.exp Λ0)⌉₊ ≤ t
  · refine (large t ht (le_trans (Nat.le_ceil _) (by exact_mod_cast hbig))).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  · push Not at hbig
    have hN : (N t : ℝ) ≤ 2 * (Nat.log 2 ⌈Real.exp (Real.exp Λ0)⌉₊ : ℝ) := by
      have h1 := N_le_two_mul_log ht
      have h2 := Nat.log_mono_right (b := 2) hbig.le
      exact_mod_cast h1.trans (Nat.mul_le_mul_left 2 h2)
    have hs : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log t) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by exact_mod_cast ht))
    have hpos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.2 (Real.log_pos (by norm_num))
    calc (N t : ℝ) ≤ 2 * (Nat.log 2 ⌈Real.exp (Real.exp Λ0)⌉₊ : ℝ) := hN
      _ = (2 * (Nat.log 2 ⌈Real.exp (Real.exp Λ0)⌉₊ : ℝ) / Real.sqrt (Real.log 2)) *
          Real.sqrt (Real.log 2) := by field_simp
      _ ≤ _ := mul_le_mul (le_max_right _ _) hs hpos.le
          (le_max_of_le_right (by positivity))

end Singmaster.SqrtLog
