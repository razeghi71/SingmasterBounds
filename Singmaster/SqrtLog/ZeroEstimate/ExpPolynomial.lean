/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.ZeroEstimate.Defs

/-!
# The exponential polynomial of the zero estimate

`core_step`: W p. 10, from (6.4) to (6.7). Given polynomials `q_j` of degree `≤ d + k`, not all
zero, and functions `g_j` (the `K^j` of W) holomorphic on `D(0, a₀/2)` with `g_0 = 1`,
`g_j(0) = 1`, `|g_j - 1| ≤ 1/10`, put `G = ∑ q_j e^{jTs} g_j`. Truncating the Taylor series of
`g_j` gives the exponential polynomial `G₀`; Lemma 5.1 bounds it, and `G` is within `m₀ / 2` of
`G₀` on `D(0, 4)`.
-/

namespace Singmaster.SqrtLog

open Metric Polynomial

private lemma sum_ite_zero_le {k : ℕ} (B : ℝ) (f : Fin (k + 1) → ℝ)
    (hf : ∀ j, j ≠ 0 → f j ≤ B) (h0 : f 0 ≤ 0) : ∑ j, f j ≤ k * B := by
  calc ∑ j, f j ≤ ∑ j : Fin (k + 1), (if j = 0 then 0 else B) := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j = 0
        · subst hj; simpa using h0
        · simpa [hj] using hf j hj
    _ = k * B := by
        rw [Fin.sum_univ_succ]
        simp [Fin.succ_ne_zero]

theorem core_step (h51 : Lemma51Statement) (hTay : TaylorTruncStatement)
    (hCb : NumCbStatement) (hA0 : NumA0Statement)
    {k d J : ℕ} {T : ℝ} (hk : 1 ≤ k) (hT : 10 * ((k : ℝ) + 1) ^ 2 ≤ T) (hd : (d : ℝ) ≤ 2 * T)
    (hJ1 : 2 * T ≤ J) (hJ2 : (J : ℝ) ≤ 2 * T + 1)
    (q : Fin (k + 1) → ℂ[X]) (hq : ∀ j, (q j).natDegree ≤ d + k) (hq0 : ∃ j, q j ≠ 0)
    (g : Fin (k + 1) → ℂ → ℂ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) (closedBall 0 (a0 k / 2)))
    (hg0 : ∀ j, g j 0 = 1) (hgz : ∀ s, g 0 s = 1)
    (hg1 : ∀ j, ∀ s ∈ closedBall (0 : ℂ) (a0 k / 2), ‖g j s - 1‖ ≤ 1 / 10) :
    ∃ (G₀ : ℂ → ℂ) (m₀ : ℝ) (s₀ : ℂ), 0 < m₀ ∧ ‖s₀‖ ≤ 1 / 2 ∧ ‖G₀ s₀‖ = m₀ ∧
      (∀ s : ℂ, ‖s‖ ≤ 5 → ‖G₀ s‖ ≤ zeroCa k (zeroNu k d J) T * m₀) ∧
      (∀ s : ℂ, ‖s‖ ≤ 4 →
        ‖(∑ j, (q j).eval s * Complex.exp (((j : ℕ) : ℂ) * T * s) * g j s) - G₀ s‖ ≤
          m₀ / 2) ∧
      (∀ (j : Fin (k + 1)) (s : ℂ), ‖s‖ ≤ 4 →
        ‖(q j).eval s * Complex.exp (((j : ℕ) : ℂ) * T * s)‖ ≤
          2 * zeroCb k (zeroNu k d J) (zeroNuMax k d J) T * m₀) := by
  classical
  have hTpos : 0 < T := by
    have : (0 : ℝ) < 10 * ((k : ℝ) + 1) ^ 2 := by positivity
    linarith
  set ρ : ℝ := a0 k / 2 with hρ
  have ha0 : 280 ≤ a0 k := hA0 k hk
  have hρ10 : 10 ≤ ρ := by rw [hρ]; linarith
  have hex : ∀ j : Fin (k + 1), ∃ P : ℂ[X], P.natDegree ≤ J ∧
      ∀ s : ℂ, ‖s‖ ≤ 5 → ‖g j s - P.eval s‖ ≤ (1 / 5) * (5 / ρ) ^ (J + 1) :=
    fun j => hTay (g j) ρ J hρ10 (hg j) (hg0 j) (hg1 j)
  choose P hPdeg hPerr using hex
  set δ' : ℝ := (1 / 5) * (5 / ρ) ^ (J + 1) with hδ'
  have hδ'eq : δ' = zeroδ' k J := by
    have : (5 : ℝ) / ρ = 10 / a0 k := by rw [hρ]; field_simp; ring
    rw [hδ', this, zeroδ']
  have h5ρ : 5 / ρ ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hδ'0 : 0 ≤ δ' := by positivity
  have hδ'1 : δ' ≤ 1 / 5 := by
    have : (5 / ρ) ^ (J + 1) ≤ 1 := pow_le_one₀ (by positivity) h5ρ
    rw [hδ']; linarith
  set Pi : Fin (k + 1) → ℂ[X] := fun j => if j = 0 then 1 else P j with hPi
  have hPi0 : Pi 0 = 1 := by simp [hPi]
  have hPideg : ∀ j, (Pi j).natDegree ≤ J := by
    intro j
    by_cases hj : j = 0
    · simp [hPi, hj]
    · simpa [hPi, hj] using hPdeg j
  have hPierr : ∀ j (s : ℂ), ‖s‖ ≤ 5 → ‖g j s - (Pi j).eval s‖ ≤ δ' := by
    intro j s hs
    by_cases hj : j = 0
    · subst hj; simp [hPi, hgz, hδ'0]
    · simpa [hPi, hj] using hPerr j s hs
  have hPilb : ∀ j (s : ℂ), ‖s‖ ≤ 5 → 1 / 2 ≤ ‖(Pi j).eval s‖ := by
    intro j s hs
    have h1 : ‖g j s - 1‖ ≤ 1 / 10 := hg1 j s (by rw [mem_closedBall, dist_zero_right]; linarith)
    have h2 := hPierr j s hs
    have h3 : ‖g j s‖ - ‖(Pi j).eval s‖ ≤ ‖g j s - (Pi j).eval s‖ := norm_sub_norm_le _ _
    have h4 : 1 - ‖g j s - 1‖ ≤ ‖g j s‖ := by
      have := norm_sub_norm_le (1 : ℂ) (1 - g j s)
      have h5 : ‖(1 : ℂ) - (1 - g j s)‖ = ‖g j s‖ := by ring_nf
      have h6 : ‖(1 : ℂ) - g j s‖ = ‖g j s - 1‖ := norm_sub_rev _ _
      rw [h5, h6] at this
      simpa using this
    linarith
  have hPine : ∀ j, Pi j ≠ 0 := by
    intro j h0
    have := hPilb j 0 (by simp)
    rw [h0] at this
    simp at this
    linarith
  set R : Fin (k + 1) → ℂ[X] := fun j => q j * Pi j with hR
  set ν : Fin (k + 1) → ℕ := fun j => if j = 0 then d + k + 1 else d + k + J + 1 with hν
  have hν_sum : ∑ j, ν j = zeroNu k d J := by
    rw [Fin.sum_univ_succ]
    simp [hν, Fin.succ_ne_zero, zeroNu]
  have hν_max : Finset.univ.sup ν = zeroNuMax k d J := by
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      by_cases hj : j = 0
      · simp [hν, hj, zeroNuMax]
      · simp [hν, hj, zeroNuMax]
    · have h1 : (1 : Fin (k + 1)) ≠ 0 := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      have := Finset.le_sup (f := ν) (Finset.mem_univ (1 : Fin (k + 1)))
      simpa [hν, h1, zeroNuMax] using this
  have hRdeg : ∀ j, (R j).degree < ν j := by
    intro j
    by_cases hR0 : R j = 0
    · rw [hR0]; simp only [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hR0]
      have h1 : (R j).natDegree ≤ (q j).natDegree + (Pi j).natDegree :=
        Polynomial.natDegree_mul_le
      by_cases hj : j = 0
      · subst hj
        have h2 : (R 0).natDegree ≤ d + k := by
          have h3 := hq 0
          have h4 : R 0 = q 0 := by simp [hR, hPi0]
          rw [h4]; exact h3
        have : (R 0).natDegree < ν 0 := by simp only [hν, ite_true]; omega
        exact_mod_cast this
      · have : (R j).natDegree < ν j := by
          have := hq j
          have := hPideg j
          simp only [hν, hj, ite_false]; omega
        exact_mod_cast this
  set G₀ : ℂ → ℂ := expPolyG k T R with hG₀
  have hG₀eq : ∀ s, G₀ s = ∑ j, (q j).eval s * (Pi j).eval s *
      Complex.exp (((j : ℕ) : ℂ) * T * s) := by
    intro s
    simp [hG₀, expPolyG, hR, Polynomial.eval_mul]
  have hcont : Continuous G₀ := by
    change Continuous (fun s : ℂ => ∑ j : Fin (k + 1), (R j).eval s *
      Complex.exp (((j : ℕ) : ℂ) * (T : ℂ) * s))
    exact continuous_finsetSum _ fun j _ => (Polynomial.continuous _).mul (by fun_prop)
  obtain ⟨s₀, hs₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn
    ⟨0, by simp⟩ hcont.norm.continuousOn
  have hs₀' : ‖s₀‖ ≤ 1 / 2 := by simpa using hs₀
  set m₀ : ℝ := ‖G₀ s₀‖ with hm₀
  have hbd : ∀ s : ℂ, ‖s‖ ≤ 1 / 2 → ‖expPolyG k T R s‖ ≤ m₀ := fun s hs => by
    have := hmax (show s ∈ closedBall (0 : ℂ) (1 / 2) by simpa using hs)
    simpa [hG₀] using this
  obtain ⟨hA, hB⟩ := h51 k T ν R m₀ hk hTpos hRdeg hbd
  rw [hν_sum] at hA
  rw [hν_sum, hν_max] at hB
  have hexp : ∀ (j : Fin (k + 1)) (s : ℂ), Complex.exp (((j : ℕ) : ℂ) * T * s) ≠ 0 :=
    fun j s => Complex.exp_ne_zero _
  have hm₀pos : 0 < m₀ := by
    rcases (norm_nonneg (G₀ s₀)).lt_or_eq with h | h
    · exact h
    · exfalso
      obtain ⟨j₀, hj₀⟩ := hq0
      have hz : ∀ s : ℂ, s ∈ closedBall (0 : ℂ) 4 → (R j₀).eval s = 0 := by
        intro s hs
        have := hB j₀ s (by simpa using hs)
        have hm0 : m₀ = 0 := by rw [hm₀]; exact h.symm
        rw [hm0, mul_zero] at this
        have h2 : ‖(R j₀).eval s * Complex.exp (((j₀ : ℕ) : ℂ) * T * s)‖ = 0 :=
          le_antisymm this (norm_nonneg _)
        rw [norm_eq_zero] at h2
        exact (mul_eq_zero.1 h2).resolve_right (hexp _ _)
      have hinf : (closedBall (0 : ℂ) 4).Infinite := by
        apply infinite_of_mem_nhds (0 : ℂ)
        exact closedBall_mem_nhds _ (by norm_num)
      have hR0 : R j₀ = 0 :=
        Polynomial.eq_zero_of_infinite_isRoot _ (hinf.mono fun s hs => hz s hs)
      rcases mul_eq_zero.1 hR0 with h1 | h1
      · exact hj₀ h1
      · exact hPine j₀ h1
  have hqe : ∀ (j : Fin (k + 1)) (s : ℂ), ‖s‖ ≤ 4 →
      ‖(q j).eval s * Complex.exp (((j : ℕ) : ℂ) * T * s)‖ ≤
        2 * zeroCb k (zeroNu k d J) (zeroNuMax k d J) T * m₀ := by
    intro j s hs
    have h1 := hB j s hs
    have h2 := hPilb j s (by linarith)
    have h3 : (R j).eval s * Complex.exp (((j : ℕ) : ℂ) * T * s) =
        ((q j).eval s * Complex.exp (((j : ℕ) : ℂ) * T * s)) * (Pi j).eval s := by
      simp only [hR, Polynomial.eval_mul]; ring
    rw [h3, norm_mul] at h1
    have hCb0 : 0 ≤ zeroCb k (zeroNu k d J) (zeroNuMax k d J) T * m₀ :=
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans h1
    nlinarith [norm_nonneg ((q j).eval s * Complex.exp (((j : ℕ) : ℂ) * T * s))]
  refine ⟨G₀, m₀, s₀, hm₀pos, hs₀', rfl, hA, ?_, hqe⟩
  intro s hs
  have hdiff : (∑ j, (q j).eval s * Complex.exp (((j : ℕ) : ℂ) * T * s) * g j s) - G₀ s =
      ∑ j, (q j).eval s * Complex.exp (((j : ℕ) : ℂ) * T * s) * (g j s - (Pi j).eval s) := by
    rw [hG₀eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hdiff]
  set Cb := zeroCb k (zeroNu k d J) (zeroNuMax k d J) T with hCbdef
  have hnb : ∀ j, ‖(q j).eval s * Complex.exp (((j : ℕ) : ℂ) * T * s) *
      (g j s - (Pi j).eval s)‖ ≤ 2 * Cb * m₀ * δ' := fun j => by
    rw [norm_mul]
    exact mul_le_mul (hqe j s hs) (hPierr j s (by linarith)) (norm_nonneg _)
      ((norm_nonneg _).trans (hqe j s hs))
  have hn0 : ‖(q 0).eval s * Complex.exp (((0 : Fin (k + 1)) : ℕ) * T * s) *
      (g 0 s - (Pi 0).eval s)‖ ≤ 0 := by
    simp [hgz, hPi0]
  have hsum := sum_ite_zero_le (k := k) (2 * Cb * m₀ * δ')
    (fun j => ‖(q j).eval s * Complex.exp (((j : ℕ) : ℂ) * T * s) *
      (g j s - (Pi j).eval s)‖) (fun j _ => hnb j) hn0
  have hfin : 2 * (k : ℝ) * Cb * δ' ≤ Real.exp (-T) := by
    have := hCb k d J T hk hT hd hJ1 hJ2
    rwa [hδ'eq]
  have hexp2 : Real.exp (-T) ≤ 1 / 2 := by
    have h1 : T + 1 ≤ Real.exp T := Real.add_one_le_exp T
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [sq_nonneg ((k : ℝ) + 1)]
  calc _ ≤ ∑ j, ‖(q j).eval s * Complex.exp (((j : ℕ) : ℂ) * T * s) *
      (g j s - (Pi j).eval s)‖ := norm_sum_le _ _
    _ ≤ k * (2 * Cb * m₀ * δ') := hsum
    _ = (2 * (k : ℝ) * Cb * δ') * m₀ := by ring
    _ ≤ Real.exp (-T) * m₀ := mul_le_mul_of_nonneg_right hfin hm₀pos.le
    _ ≤ 1 / 2 * m₀ := mul_le_mul_of_nonneg_right hexp2 hm₀pos.le
    _ = m₀ / 2 := by ring

end Singmaster.SqrtLog
