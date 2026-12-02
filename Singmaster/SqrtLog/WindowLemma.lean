/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.ParameterFacts
import Singmaster.SqrtLog.Radius
import Singmaster.SqrtLog.Precision

/-!
# The window lemma (Lemma 7.2')

Lemma 7.2' with `k = 2`: for `log log t` large, `M ∈ [√L, M₁]` and an integer
`x₀ ∈ [M, 2M]`, at most `L/M` pairs `(n, m)` of the left half with `C(n, m) = t` have
`|m - x₀| ≤ r_M`. It is assembled from the three interface statements and the parameter facts
`param_*`.
-/

namespace Singmaster.SqrtLog

open Metric Polynomial

/-- **Lemma 7.2'**. -/
theorem window_card (hI : InterpolatingStatement) (hC : CurveStatement)
    (hZ : ZeroEstimateStatement) :
    ∃ Λ : ℝ, ∀ t : ℕ, 2 ≤ t → ∀ (M : ℝ) (x₀ : ℕ), Regime Λ (Real.log t) M x₀ →
      (((halfReps t).filter fun p => |(p.2 : ℝ) - x₀| ≤ rM (Real.log t) M).card : ℝ) ≤
        Real.log t / M := by
  obtain ⟨Λ1, h1⟩ := param_exp30
  obtain ⟨Λ2, h2⟩ := param_logx0
  obtain ⟨Λ3, h3⟩ := param_d50
  obtain ⟨Λ4, h4⟩ := param_T90
  obtain ⟨Λ5, h5⟩ := param_d_le
  obtain ⟨Λ6, h6⟩ := param_eta
  obtain ⟨Λ7, h7⟩ := param_count_small
  obtain ⟨Λ8, h8⟩ := param_radius
  obtain ⟨Λ9, h9⟩ := param_delta3
  obtain ⟨Λ10, h10⟩ := param_delta5
  refine ⟨max Λ1 (max Λ2 (max Λ3 (max Λ4 (max Λ5 (max Λ6 (max Λ7 (max Λ8 (max Λ9 Λ10)))))))),
    fun t ht M x₀ hr => ?_⟩
  have r1 := h1 _ M x₀ (hr.mono (by simp))
  have r2 := h2 _ M x₀ (hr.mono (by simp))
  have r3 := h3 _ M (hr.toRegimeM.mono (by simp))
  have r4 := h4 _ M x₀ (hr.mono (by simp))
  have r5 := h5 _ M x₀ (hr.mono (by simp))
  have r6 := h6 _ M x₀ (hr.mono (by simp))
  have r7 := h7 _ M (hr.toRegimeM.mono (by simp))
  have r8 := h8 _ M x₀ (hr.mono (by simp))
  have r9 := h9 _ M x₀ (hr.mono (by simp))
  have r10 := h10 _ M x₀ (hr.mono (by simp))
  have hL : 1 < Real.log t := hr.one_lt
  have hMpos : 0 < M := lt_of_lt_of_le (Real.sqrt_pos.2 (by linarith)) hr.sqrt_le
  have ha := a0_two_ge
  have hx2 : (2 : ℝ) ≤ x₀ := by linarith [Real.add_one_le_exp 30]
  have hx1 : (1 : ℝ) ≤ x₀ := by linarith
  have hx0 : (0 : ℝ) < x₀ := by linarith
  have rM4 : rM (Real.log t) M ≤ M / 4 :=
    (rM_le_div _ _).trans (div_le_div_of_nonneg_left hMpos.le (by norm_num) (by linarith))
  have rx : rM (Real.log t) M ≤ (x₀ : ℝ) / 4 := rM4.trans (by linarith [hr.le_x₀])
  have rba : rM (Real.log t) M ≤ (x₀ : ℝ) / (4 * a0 2) :=
    (rM_le_div _ _).trans (div_le_div_of_nonneg_right hr.le_x₀ (by linarith))
  set S := (halfReps t).filter (fun p => |(p.2 : ℝ) - x₀| ≤ rM (Real.log t) M) with hS
  by_cases hcard : S.card < 3 * (dd (Real.log t) M + 1)
  · have h1' : S.card ≤ 3 * dd (Real.log t) M + 2 := by omega
    have h2' : (S.card : ℝ) ≤ 3 * (dd (Real.log t) M : ℝ) + 2 := by exact_mod_cast h1'
    linarith
  · push Not at hcard
    have hd50 : 50 ≤ dd (Real.log t) M := r3
    have hD12 : 12 ≤ (2 + 1) * (dd (Real.log t) M + 1) := by omega
    obtain ⟨F, κ, hFh, hκh, hF1, hF2, hF3, hF4, hF5⟩ := hI t x₀ ht r1 r2
    have hmem : ∀ p ∈ S, p.1.choose p.2 = t ∧ 2 * p.2 ≤ p.1 ∧
        |(p.2 : ℝ) - x₀| ≤ rM (Real.log t) M := by
      intro p hp
      rw [hS, Finset.mem_filter, mem_halfReps ht] at hp
      exact ⟨hp.1.1, hp.1.2, hp.2⟩
    have hT : ∀ p ∈ S, |(p.2 : ℝ) - x₀| ≤ rM (Real.log t) M ∧
        ‖F (p.2 : ℂ) - (p.1 : ℂ)‖ ≤ Real.exp (-(Real.log t / x₀) ^ 3) := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := hmem p hp
      exact ⟨h3, hF1 p.1 p.2 h1 h2 (h3.trans (by linarith))⟩
    obtain ⟨A, hAdeg, hAne, hAeq⟩ := hC 2 (dd (Real.log t) M) x₀ (Real.log t / x₀)
      (Real.exp (-(Real.log t / x₀) ^ 3)) (rM (Real.log t) M) F S (by norm_num)
      (by exact_mod_cast hx2) hD12 (div_nonneg (by linarith) hx0.le) hFh hF2
      (Real.exp_pos _).le r9 (le_min rx r8) hT
    have hcast : (((x₀ : ℕ) : ℝ) : ℂ) = (x₀ : ℂ) := Complex.ofReal_natCast x₀
    have hdistC : ∀ a b : ℕ, ‖(a : ℂ) - (b : ℂ)‖ = |(a : ℝ) - b| := fun a b => by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.2 : ℂ)) (S : Set (ℕ × ℕ)) := by
      intro p hp q hq hpq
      have hpq' : p.2 = q.2 := by
        have h : (p.2 : ℂ) = (q.2 : ℂ) := hpq
        exact_mod_cast h
      exact halfReps_injOn_snd ht (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1
        (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).1 hpq'
    have hZ' := hZ 2 (dd (Real.log t) M) (Real.log t) (x₀ : ℝ)
      (2 * (Real.log x₀ + 4) / x₀ + 2 * Real.exp (-(Real.log t / x₀) / 5))
      (Real.exp (-(Real.log t / x₀) ^ 3)) κ F A (S.image fun p => (p.2 : ℂ)) (by norm_num)
      (by linarith) hx1
      (by have := Real.exp_pos (-(Real.log t / x₀) / 5)
          have : 0 ≤ Real.log x₀ := Real.log_nonneg hx1
          positivity)
      (by norm_num; exact r4) r5 (by simpa using r6)
      (by simpa only [hcast] using hκh) (by simpa only [hcast] using hF4) hF5
      (by simpa only [hcast] using hF3) hAdeg hAne (Real.exp_pos _).le r10
      (by
        intro z hz
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
        rw [mem_closedBall, hcast, Complex.dist_eq, hdistC]
        exact (hmem p hp).2.2.trans rba)
      (by
        intro z hz z' hz' hne
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz'
        have hpq : p.2 ≠ q.2 := fun h => hne (by rw [h])
        rw [hdistC]
        rcases lt_or_gt_of_ne hpq with h | h
        · have : (p.2 : ℝ) + 1 ≤ q.2 := by exact_mod_cast h
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        · have : (q.2 : ℝ) + 1 ≤ p.2 := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]
          linarith)
      (by
        intro z hz
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨h1, h2, h3⟩ := hmem p hp
        refine ⟨(p.1 : ℂ), ?_, ((hT p hp).2)⟩
        have := hAeq p hp
        simpa using this)
    rw [Finset.card_image_of_injOn hinj] at hZ'
    refine hZ'.trans ?_
    have hT0 : zeroT 2 (Real.log t) (x₀ : ℝ) = Real.log t / (a0 2 * x₀) := rfl
    rw [hT0]
    have hfin : 17 * (4 * ((2 : ℕ) : ℝ) + 3) * (Real.log t / (a0 2 * x₀)) ≤ Real.log t / M := by
      have hapos : 0 < a0 2 := by linarith
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hMpos]
      have : M ≤ x₀ := hr.le_x₀
      push_cast
      have h1 : 187 * M ≤ a0 2 * x₀ := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ Real.log t)]
    exact hfin

end Singmaster.SqrtLog
