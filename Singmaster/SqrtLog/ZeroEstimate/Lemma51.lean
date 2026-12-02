/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.ZeroEstimate.Lemma51.CircleEstimates
import Singmaster.SqrtLog.ZeroEstimate.Lemma51.CauchyEstimates
import Singmaster.SqrtLog.ZeroEstimate.Lemma51.Product

/-!
# Growth of exponential polynomials (W Lemma 5.1)

`lemma51 : Lemma51Statement`.  The proof follows W §5: the Laplace transform
`Y(w) = ∑ r_{jp} p! (w - jT)^{-p-1} = ∑_{t<ν} y_t χ_t(w)/χ(w)` is integrated over the circle
`|w| = ϱ` (for (a)) and over the circles `|w - jT| = T/2` (for (b)), with `|y_t| ≤ t! 2^t m₀` by
Cauchy's estimates.
-/

namespace Singmaster.SqrtLog.Lemma51

open Polynomial Metric

lemma norm_cpole {k : ℕ} {T : ℝ} (hT : 0 < T) (j : Fin (k + 1)) :
    ‖cpole k T j‖ = ((j : ℕ) : ℝ) * T := by
  unfold cpole
  rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]

lemma norm_cpole_sub {k : ℕ} {T : ℝ} (hT : 0 < T) (h j : Fin (k + 1)) :
    ‖cpole k T h - cpole k T j‖ = |((h : ℕ) : ℝ) - ((j : ℕ) : ℝ)| * T := by
  have : cpole k T h - cpole k T j =
      ((((h : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * T : ℝ) := by
    unfold cpole; push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hT]

lemma norm_chi_eval {ι : Type*} [Fintype ι] (c : ι → ℂ) (ν : ι → ℕ) (z : ℂ) :
    ‖(chi c ν).eval z‖ = ∏ h, ‖z - c h‖ ^ ν h := by
  unfold chi
  rw [eval_prod, norm_prod]
  simp [eval_pow, norm_pow]

lemma dom_chi {ι : Type*} [Fintype ι] (c : ι → ℂ) (ν : ι → ℕ) (b : ι → ℝ)
    (hb : ∀ h, ‖c h‖ ≤ b h) : Dom (chi c ν) (∏ h, (X + C (b h)) ^ ν h) :=
  Dom.prod _ (fun h _ => (Dom.X_sub_C (hb h)).pow _)

lemma eval_gprod {ι : Type*} [Fintype ι] (b : ι → ℝ) (ν : ι → ℕ) (x : ℝ) :
    (∏ h, (X + C (b h)) ^ ν h : ℝ[X]).eval x = ∏ h, (x + b h) ^ ν h := by
  simp [eval_prod]

lemma abs_sub_ge_one (a b : ℕ) (h : a ≠ b) : 1 ≤ |(a : ℝ) - b| := by
  rcases lt_or_gt_of_ne h with h | h
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith

lemma norm_exp_le {s z : ℂ} {S Z : ℝ} (hs : ‖s‖ ≤ S) (hz : ‖z‖ ≤ Z) :
    ‖Complex.exp (s * z)‖ ≤ Real.exp (S * Z) := by
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  calc (s * z).re ≤ ‖s * z‖ := Complex.re_le_norm _
    _ = ‖s‖ * ‖z‖ := norm_mul _ _
    _ ≤ S * Z := mul_le_mul hs hz (norm_nonneg _) ((norm_nonneg _).trans hs)

section Main

variable {k : ℕ} {T : ℝ} {ν : Fin (k + 1) → ℕ} {R : Fin (k + 1) → ℂ[X]} {m₀ : ℝ}

lemma part_a (hT : 0 < T) (hk : 1 ≤ k) (hdeg : ∀ j, (R j).degree < ν j)
    (hG : ∀ s : ℂ, ‖s‖ ≤ 1 / 2 → ‖expPolyG k T R s‖ ≤ m₀) (s : ℂ) (hs : ‖s‖ ≤ 5) :
    ‖expPolyG k T R s‖ ≤ zeroCa k (∑ j, ν j) T * m₀ := by
  set c := cpole k T with hc
  set νt : ℕ := ∑ j, ν j with hνt
  set ϱ : ℝ := max (2 * k * T) (2 * (νt : ℝ)) with hϱ
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkT : 0 < (k : ℝ) * T := by positivity
  have hϱ1 : 2 * k * T ≤ ϱ := le_max_left _ _
  have hϱ2 : 2 * (νt : ℝ) ≤ ϱ := le_max_right _ _
  have hϱpos : 0 < ϱ := by linarith
  have hm₀ : 0 ≤ m₀ := (norm_nonneg _).trans (hG 0 (by simp))
  have hcnorm : ∀ h : Fin (k + 1), ‖c h‖ ≤ k * T := by
    intro h
    rw [hc, norm_cpole hT]
    have : ((h : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp h.isLt
    exact mul_le_mul_of_nonneg_right this hT.le
  have hcne : ∀ h, ‖c h - 0‖ ≠ ϱ := fun h => by
    rw [sub_zero]; have := hcnorm h; intro e; linarith
  have hcin : ∀ h, ‖c h - 0‖ < ϱ := fun h => by
    rw [sub_zero]; have := hcnorm h; linarith
  have hrep : expPolyG k T R s = ∑ j, if ‖c j - 0‖ < ϱ then
      ∑ p ∈ Finset.range (ν j), (R j).coeff p * (s ^ p * Complex.exp (s * c j)) else 0 := by
    rw [expPolyG_eq hdeg]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ite_eq_left (hcin j)]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [hc, mul_comm s]
  have hy := yco_norm_le m₀ hdeg hG
  -- lower bound of `χ` on the circle
  have hlow : ∀ z ∈ sphere (0 : ℂ) ϱ, (ϱ / 2) ^ νt ≤ ‖(chi c ν).eval z‖ := by
    intro z hz
    have hzn : ‖z‖ = ϱ := by simpa using hz
    rw [norm_chi_eval, hνt, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun h _ => by positivity) (fun h _ => ?_)
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have := hcnorm h
    have h2 : ‖z‖ - ‖c h‖ ≤ ‖z - c h‖ := norm_sub_norm_le _ _
    linarith
  have hM : ∀ z ∈ sphere (0 : ℂ) ϱ, ‖Yfun c ν (fun j p => (R j).coeff p) z‖ ≤
      3 ^ νt * m₀ * ∑ t ∈ Finset.range νt, (t.factorial : ℝ) * 2 ^ t / ϱ ^ (t + 1) := by
    intro z hz
    have hzn : ‖z‖ = ϱ := by simpa using hz
    have hz0 : z ≠ 0 := by
      intro e; rw [e, norm_zero] at hzn; linarith
    have hχpos : (ϱ / 2) ^ νt ≤ ‖(chi c ν).eval z‖ := hlow z hz
    have hχ : (chi c ν).eval z ≠ 0 := by
      intro e
      rw [e, norm_zero] at hχpos
      have : 0 < (ϱ / 2) ^ νt := by positivity
      linarith
    have hd := dom_chi c ν (fun _ => (k : ℝ) * T) hcnorm
    have hE : (∏ h, (X + C ((k : ℝ) * T)) ^ ν h : ℝ[X]).eval ‖z‖ ≤
        3 ^ νt * ‖(chi c ν).eval z‖ := by
      rw [eval_gprod, hzn, hνt, Finset.prod_pow_eq_pow_sum, ← hνt]
      calc (ϱ + k * T) ^ νt ≤ (3 * (ϱ / 2)) ^ νt :=
            pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 3 ^ νt * (ϱ / 2) ^ νt := mul_pow _ _ _
        _ ≤ 3 ^ νt * ‖(chi c ν).eval z‖ := by gcongr
    have := Y_norm_le c ν (fun j p => (R j).coeff p) z hz0 hχ _ hd (3 ^ νt) m₀ hE hy
    rw [hzn] at this
    exact this
  have hB : ∀ z ∈ sphere (0 : ℂ) ϱ, ‖Complex.exp (s * z)‖ ≤ Real.exp (5 * ϱ) := by
    intro z hz
    have hzn : ‖z‖ = ϱ := by simpa using hz
    exact norm_exp_le hs hzn.le
  rw [hrep]
  refine (circ_bound c ν (fun j p => (R j).coeff p) 0 ϱ hϱpos hcne s _ _ hM hB).trans ?_
  have hS : ϱ * ∑ t ∈ Finset.range νt, (t.factorial : ℝ) * 2 ^ t / ϱ ^ (t + 1) ≤ νt := by
    have e : ϱ * ∑ t ∈ Finset.range νt, (t.factorial : ℝ) * 2 ^ t / ϱ ^ (t + 1) =
        ∑ t ∈ Finset.range νt, (t.factorial : ℝ) * (2 / ϱ) ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [div_pow, pow_succ]
      field_simp
    rw [e]
    refine (sum_fact_pow_le νt (by positivity)).trans ?_
    have : ((νt : ℝ) * (2 / ϱ)) ^ νt ≤ 1 := by
      refine pow_le_one₀ (by positivity) ?_
      rw [mul_div_assoc', div_le_one hϱpos]
      linarith
    rw [max_eq_left this, mul_one]
  unfold zeroCa
  have hexp : 0 < Real.exp (5 * ϱ) := Real.exp_pos _
  have h3 : (0 : ℝ) ≤ 3 ^ νt := by positivity
  calc ϱ * ((3 ^ νt * m₀ * ∑ t ∈ Finset.range νt, (t.factorial : ℝ) * 2 ^ t / ϱ ^ (t + 1)) *
        Real.exp (5 * ϱ))
      = (3 ^ νt * m₀ * Real.exp (5 * ϱ)) *
        (ϱ * ∑ t ∈ Finset.range νt, (t.factorial : ℝ) * 2 ^ t / ϱ ^ (t + 1)) := by ring
    _ ≤ (3 ^ νt * m₀ * Real.exp (5 * ϱ)) * νt := by gcongr
    _ = ↑νt * 3 ^ νt * Real.exp (5 * max (2 * ↑k * T) (2 * ↑νt)) * m₀ := by rw [hϱ]; ring

lemma part_b (hT : 0 < T) (hdeg : ∀ j, (R j).degree < ν j)
    (hG : ∀ s : ℂ, ‖s‖ ≤ 1 / 2 → ‖expPolyG k T R s‖ ≤ m₀) (j : Fin (k + 1)) (s : ℂ)
    (hs : ‖s‖ ≤ 4) :
    ‖(R j).eval s * Complex.exp (((j : ℕ) : ℂ) * (T : ℂ) * s)‖ ≤
      zeroCb k (∑ j, ν j) (Finset.univ.sup ν) T * m₀ := by
  set c := cpole k T with hc
  set νt : ℕ := ∑ j, ν j with hνt
  set νm : ℕ := Finset.univ.sup ν with hνm
  have hm₀ : 0 ≤ m₀ := (norm_nonneg _).trans (hG 0 (by simp))
  have hρ : 0 < T / 2 := by positivity
  have hjk : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.isLt
  have hdist : ∀ h : Fin (k + 1), h ≠ j → T ≤ ‖c h - c j‖ := by
    intro h hh
    rw [hc, norm_cpole_sub hT]
    have := abs_sub_ge_one (h : ℕ) (j : ℕ) (fun e => hh (Fin.ext e))
    nlinarith
  have hcne : ∀ h, ‖c h - c j‖ ≠ T / 2 := by
    intro h e
    by_cases hh : h = j
    · subst hh
      rw [sub_self, norm_zero] at e
      linarith
    · have := hdist h hh
      linarith
  have hrep : (R j).eval s * Complex.exp (((j : ℕ) : ℂ) * (T : ℂ) * s) =
      ∑ h, if ‖c h - c j‖ < T / 2 then
        ∑ p ∈ Finset.range (ν h), (R h).coeff p * (s ^ p * Complex.exp (s * c h)) else 0 := by
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left (by rw [sub_self, norm_zero]; exact hρ),
        eval_eq_sum_of_degree_lt (hdeg j), Finset.sum_mul]
      have hexp : Complex.exp (((j : ℕ) : ℂ) * (T : ℂ) * s) = Complex.exp (s * c j) := by
        rw [hc]; unfold cpole; congr 1; ring
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [hexp]
      ring
    · intro h _ hh
      have := hdist h hh
      rw [ite_eq_right (by intro e; linarith)]
    · simp
  have hy := yco_norm_le m₀ hdeg hG
  have hsph : ∀ z ∈ sphere (c j) (T / 2), ‖z - c j‖ = T / 2 := fun z hz => by
    rw [← dist_eq_norm]; exact mem_sphere.mp hz
  have hzb : ∀ z ∈ sphere (c j) (T / 2), T / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ (j : ℕ) * T + T / 2 := by
    intro z hz
    have hzn := hsph z hz
    have hcj : ‖c j‖ = (j : ℕ) * T := by rw [hc, norm_cpole hT]
    have h1 : ‖z‖ - ‖c j‖ ≤ ‖z - c j‖ := norm_sub_norm_le _ _
    have h2 : ‖z - c j‖ ≤ ‖z‖ + ‖c j‖ := norm_sub_le _ _
    have h3 : ‖c j‖ - ‖z‖ ≤ ‖c j - z‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev] at h3
    refine ⟨?_, by linarith⟩
    rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
    · have h4 : ‖c j‖ = 0 := by rw [hcj, h0]; simp
      linarith
    · have : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast h0
      nlinarith
  have hden : ∀ z ∈ sphere (c j) (T / 2), ∀ h : Fin (k + 1),
      T * max (|((h : ℕ) : ℝ) - ((j : ℕ) : ℝ)| - 1 / 2) (1 / 2) ≤ ‖z - c h‖ := by
    intro z hz h
    have hzn := hsph z hz
    have h1 : ‖c j - c h‖ ≤ ‖c j - z‖ + ‖z - c h‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev (c j) z, hzn] at h1
    have h2 : ‖c j - c h‖ = |((h : ℕ) : ℝ) - ((j : ℕ) : ℝ)| * T := by
      rw [norm_sub_rev, hc, norm_cpole_sub hT]
    rw [h2] at h1
    rw [mul_max_of_nonneg _ _ hT.le]
    refine max_le (by linarith) ?_
    by_cases hh : h = j
    · subst hh
      rw [hzn] at *
      linarith
    · have := abs_sub_ge_one (h : ℕ) (j : ℕ) (fun e => hh (Fin.ext e))
      nlinarith
  have hdenpos : ∀ h : Fin (k + 1), 0 < max (|((h : ℕ) : ℝ) - ((j : ℕ) : ℝ)| - 1 / 2) (1 / 2) :=
    fun h => lt_max_of_lt_right (by norm_num)
  have hratio : ∀ z ∈ sphere (c j) (T / 2), ∀ h : Fin (k + 1),
      ‖z‖ + ‖c h‖ ≤ rho (j : ℕ) (h : ℕ) * ‖z - c h‖ := by
    intro z hz h
    have hch : ‖c h‖ = (h : ℕ) * T := by rw [hc, norm_cpole hT]
    have hzu := (hzb z hz).2
    have hrho0 : 0 ≤ rho (j : ℕ) (h : ℕ) := by
      have := rho_ge_one (j : ℕ) (h : ℕ); linarith
    calc ‖z‖ + ‖c h‖ ≤ (((h : ℕ) : ℝ) + ((j : ℕ) : ℝ) + 1 / 2) * T := by
          rw [hch]; linarith
      _ = rho (j : ℕ) (h : ℕ) * (T * max (|((h : ℕ) : ℝ) - ((j : ℕ) : ℝ)| - 1 / 2) (1 / 2)) := by
          unfold rho
          have := (hdenpos h).ne'
          field_simp
      _ ≤ rho (j : ℕ) (h : ℕ) * ‖z - c h‖ := mul_le_mul_of_nonneg_left (hden z hz h) hrho0
  set Ξ : ℝ := (((k : ℝ) + 1) * 2 ^ (4 * k + 2)) ^ νm with hΞ
  have hΞ0 : 0 ≤ Ξ := by rw [hΞ]; positivity
  have hprod : ∏ h : Fin (k + 1), rho (j : ℕ) (h : ℕ) ^ ν h ≤ Ξ := by
    calc ∏ h : Fin (k + 1), rho (j : ℕ) (h : ℕ) ^ ν h
        ≤ ∏ h : Fin (k + 1), rho (j : ℕ) (h : ℕ) ^ νm := by
          refine Finset.prod_le_prod₀ (fun h _ => ?_) (fun h _ => ?_)
          · have := rho_ge_one (j : ℕ) (h : ℕ); positivity
          · exact pow_le_pow_right₀ (rho_ge_one _ _)
              (Finset.le_sup (f := ν) (Finset.mem_univ h))
      _ = (∏ h : Fin (k + 1), rho (j : ℕ) (h : ℕ)) ^ νm := Finset.prod_pow _ _ _
      _ = (∏ h ∈ Finset.range (k + 1), rho (j : ℕ) h) ^ νm := by
          rw [Fin.prod_univ_eq_prod_range (fun h => rho (j : ℕ) h) (k + 1)]
      _ ≤ Ξ := by
          refine pow_le_pow_left₀ (Finset.prod_nonneg (fun h _ => ?_)) (prod_rho_le k j hjk) _
          have := rho_ge_one (j : ℕ) h; linarith
  have hM : ∀ z ∈ sphere (c j) (T / 2), ‖Yfun c ν (fun j p => (R j).coeff p) z‖ ≤
      Ξ * m₀ * ∑ t ∈ Finset.range νt, (t.factorial : ℝ) * 2 ^ t * (2 / T) ^ (t + 1) := by
    intro z hz
    have ⟨hza, hzu⟩ := hzb z hz
    have ha : 0 < ‖z‖ := by linarith
    have hz0 : z ≠ 0 := norm_pos_iff.mp ha
    have hχpos : 0 < ‖(chi c ν).eval z‖ := by
      rw [norm_chi_eval]
      refine Finset.prod_pos (fun h _ => pow_pos ?_ _)
      have h1 := hden z hz h
      have : 0 < T * max (|((h : ℕ) : ℝ) - ((j : ℕ) : ℝ)| - 1 / 2) (1 / 2) := by
        have := hdenpos h; positivity
      linarith
    have hχ : (chi c ν).eval z ≠ 0 := fun e => by
      rw [e, norm_zero] at hχpos; exact lt_irrefl _ hχpos
    have hd := dom_chi c ν (fun h => ‖c h‖) (fun h => le_rfl)
    have hE : (∏ h, (X + C ‖c h‖) ^ ν h : ℝ[X]).eval ‖z‖ ≤ Ξ * ‖(chi c ν).eval z‖ := by
      rw [eval_gprod, norm_chi_eval]
      calc ∏ h : Fin (k + 1), (‖z‖ + ‖c h‖) ^ ν h ≤
          ∏ h : Fin (k + 1), (rho (j : ℕ) (h : ℕ) * ‖z - c h‖) ^ ν h := by
            refine Finset.prod_le_prod₀ (fun h _ => by positivity) (fun h _ => ?_)
            exact pow_le_pow_left₀ (by positivity) (hratio z hz h) _
        _ = (∏ h : Fin (k + 1), rho (j : ℕ) (h : ℕ) ^ ν h) * ∏ h, ‖z - c h‖ ^ ν h := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl (fun h _ => mul_pow _ _ _)
        _ ≤ Ξ * ∏ h, ‖z - c h‖ ^ ν h := by
            refine mul_le_mul_of_nonneg_right hprod (Finset.prod_nonneg (fun h _ => by positivity))
    have := Y_norm_le c ν (fun j p => (R j).coeff p) z hz0 hχ _ hd Ξ m₀ hE hy
    refine this.trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t _ => ?_)) (mul_nonneg hΞ0 hm₀)
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [inv_eq_one_div, div_le_div_iff₀ ha hT]
    linarith
  have hB : ∀ z ∈ sphere (c j) (T / 2), ‖Complex.exp (s * z)‖ ≤ Real.exp ((4 * k + 2) * T) := by
    intro z hz
    have hzu := (hzb z hz).2
    have hjT : ((j : ℕ) : ℝ) * T ≤ k * T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) hT.le
    have := norm_exp_le hs (show ‖z‖ ≤ ((k : ℝ) + 1 / 2) * T by linarith)
    calc ‖Complex.exp (s * z)‖ ≤ Real.exp (4 * (((k : ℝ) + 1 / 2) * T)) := this
      _ = Real.exp ((4 * k + 2) * T) := by congr 1; ring
  rw [hrep]
  refine (circ_bound c ν (fun j p => (R j).coeff p) (c j) (T / 2) hρ hcne s _ _ hM hB).trans ?_
  have hS : T / 2 * ∑ t ∈ Finset.range νt, (t.factorial : ℝ) * 2 ^ t * (2 / T) ^ (t + 1) ≤
      νt * max 1 (((νt : ℝ) * (4 / T)) ^ νt) := by
    have e : T / 2 * ∑ t ∈ Finset.range νt, (t.factorial : ℝ) * 2 ^ t * (2 / T) ^ (t + 1) =
        ∑ t ∈ Finset.range νt, (t.factorial : ℝ) * (4 / T) ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [show (4 : ℝ) / T = 2 * (2 / T) by ring, mul_pow, pow_succ]
      field_simp
    rw [e]
    exact sum_fact_pow_le νt (by positivity)
  unfold zeroCb
  have hexp : 0 < Real.exp ((4 * k + 2) * T) := Real.exp_pos _
  have hmx : 0 ≤ max 1 (((νt : ℝ) * (4 / T)) ^ νt) := le_max_of_le_left zero_le_one
  have hmx' : max 1 ((4 * (νt : ℝ) / T) ^ νt) = max 1 (((νt : ℝ) * (4 / T)) ^ νt) := by
    rw [show 4 * (νt : ℝ) / T = νt * (4 / T) by ring]
  rw [hmx']
  have hP : 0 ≤ (νt : ℝ) * Ξ * Real.exp ((4 * k + 2) * T) *
      max 1 (((νt : ℝ) * (4 / T)) ^ νt) * m₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hΞ0) hexp.le) hmx) hm₀
  calc _ = Ξ * m₀ * Real.exp ((4 * k + 2) * T) *
        (T / 2 * ∑ t ∈ Finset.range νt, (t.factorial : ℝ) * 2 ^ t * (2 / T) ^ (t + 1)) := by ring
    _ ≤ Ξ * m₀ * Real.exp ((4 * k + 2) * T) * (νt * max 1 (((νt : ℝ) * (4 / T)) ^ νt)) :=
        mul_le_mul_of_nonneg_left hS (mul_nonneg (mul_nonneg hΞ0 hm₀) hexp.le)
    _ = (νt : ℝ) * Ξ * Real.exp ((4 * k + 2) * T) *
      max 1 (((νt : ℝ) * (4 / T)) ^ νt) * m₀ := by ring
    _ ≤ _ := by linarith

end Main

end Singmaster.SqrtLog.Lemma51

namespace Singmaster.SqrtLog

open Polynomial

/-- **W Lemma 5.1.** -/
theorem lemma51 : Lemma51Statement := by
  intro k T ν R m₀ hk hT hdeg hG
  exact ⟨fun s hs => Lemma51.part_a hT hk hdeg hG s hs,
    fun j s hs => Lemma51.part_b hT hdeg hG j s hs⟩

end Singmaster.SqrtLog
