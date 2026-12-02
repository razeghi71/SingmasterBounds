/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Statements

/-!
# Perturbation of the interpolation determinants

The determinant `det[(m_i - x₀)^a n_i^b]` is within `1/2` of `det[(m_i - x₀)^a F(m_i)^b]` when
`|F(m_i) - n_i| ≤ δ ≤ δ₃` (W Prop. 4.1, perturbation step).  Generic ingredients: a Lipschitz
bound for finite products and for determinants with uniformly bounded entries.
-/

namespace Singmaster.SqrtLog

open Metric

lemma curveP_prod_sub_le {α : Type*} (s : Finset α) (f g : α → ℂ) (E e : ℝ) (hE : 0 ≤ E)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ E) (hg : ∀ i ∈ s, ‖g i‖ ≤ E) (hfg : ∀ i ∈ s, ‖f i - g i‖ ≤ e) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ s.card * E ^ (s.card - 1) * e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, ‖f i‖ ≤ E := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg' : ∀ i ∈ s, ‖g i‖ ≤ E := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hfg' : ∀ i ∈ s, ‖f i - g i‖ ≤ e := fun i hi => hfg i (Finset.mem_insert_of_mem hi)
    have ih' := ih hf' hg' hfg'
    have he : 0 ≤ e := (norm_nonneg _).trans (hfg a (Finset.mem_insert_self a s))
    have hpg : ‖∏ i ∈ s, g i‖ ≤ E ^ s.card := by
      rw [norm_prod]
      calc ∏ i ∈ s, ‖g i‖ ≤ ∏ _i ∈ s, E :=
            Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) hg'
        _ = E ^ s.card := by simp
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have key : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i
        = f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by ring
    rw [key]
    have h1 : ‖f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)‖ ≤ E * (s.card * E ^ (s.card - 1) * e) := by
      rw [norm_mul]
      exact mul_le_mul (hf a (Finset.mem_insert_self a s)) ih' (norm_nonneg _) hE
    have h2 : ‖(f a - g a) * ∏ i ∈ s, g i‖ ≤ e * E ^ s.card := by
      rw [norm_mul]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s)) hpg (norm_nonneg _) he
    have h3 : E * (s.card * E ^ (s.card - 1) * e) ≤ s.card * E ^ s.card * e := by
      rcases Nat.eq_zero_or_pos s.card with h0 | hpos
      · simp [h0]
      · have : E * E ^ (s.card - 1) = E ^ s.card := by
          rw [← pow_succ']; congr 1; omega
        have h4 : E * (s.card * E ^ (s.card - 1) * e) = s.card * (E * E ^ (s.card - 1)) * e := by
          ring
        rw [h4, this]
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ E * (s.card * E ^ (s.card - 1) * e) + e * E ^ s.card := add_le_add h1 h2
      _ ≤ s.card * E ^ s.card * e + e * E ^ s.card := by linarith
      _ = ((s.card + 1 : ℕ) : ℝ) * E ^ (s.card + 1 - 1) * e := by
          rw [Nat.add_sub_cancel]; push_cast; ring

lemma curveP_pow_sub_le (x y : ℂ) (b : ℕ) (M δ : ℝ) (hM : 0 ≤ M) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M)
    (hxy : ‖x - y‖ ≤ δ) : ‖x ^ b - y ^ b‖ ≤ b * M ^ (b - 1) * δ := by
  have := curveP_prod_sub_le (Finset.range b) (fun _ => x) (fun _ => y) M δ hM
    (fun _ _ => hx) (fun _ _ => hy) (fun _ _ => hxy)
  simpa using this

lemma curveP_det_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι ℂ)
    (E e : ℝ) (hE : 0 ≤ E) (hM : ∀ i j, ‖M i j‖ ≤ E) (hN : ∀ i j, ‖N i j‖ ≤ E)
    (hMN : ∀ i j, ‖M i j - N i j‖ ≤ e) :
    ‖M.det - N.det‖ ≤ (Fintype.card ι).factorial * Fintype.card ι *
      E ^ (Fintype.card ι - 1) * e := by
  rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  have hterm : ∀ σ : Equiv.Perm ι,
      ‖(↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * ∏ i, M (σ i) i
        - (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * ∏ i, N (σ i) i‖ ≤
        Fintype.card ι * E ^ (Fintype.card ι - 1) * e := by
    intro σ
    rw [← mul_sub, norm_mul]
    have hs : ‖(↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hs, one_mul]
    have := curveP_prod_sub_le (Finset.univ : Finset ι) (fun i => M (σ i) i)
      (fun i => N (σ i) i) E e hE (fun i _ => hM _ _) (fun i _ => hN _ _) (fun i _ => hMN _ _)
    simpa using this
  calc _ ≤ ∑ σ : Equiv.Perm ι, ‖(↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * ∏ i, M (σ i) i
        - (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * ∏ i, N (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, (Fintype.card ι * E ^ (Fintype.card ι - 1) * e) :=
        Finset.sum_le_sum fun σ _ => hterm σ
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]; ring

theorem curve_perturb (k d x₀ : ℕ) (ℓ δ : ℝ) (F : ℂ → ℂ) (hk : 1 ≤ k) (hx₀ : 2 ≤ x₀)
    (hF : ∀ z ∈ closedBall (x₀ : ℂ) ((x₀ : ℝ) / 2), ‖F z‖ ≤ curveBF x₀ ℓ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ curveδ3 k d x₀ ℓ)
    (n m : Fin (k + 1) × Fin (d + 1) → ℕ)
    (hm : ∀ i, |((m i : ℕ) : ℝ) - x₀| ≤ (x₀ : ℝ) / 2)
    (hFm : ∀ i, ‖F ((m i : ℕ) : ℂ) - ((n i : ℕ) : ℂ)‖ ≤ δ) :
    ‖(Matrix.of fun (i : Fin (k + 1) × Fin (d + 1)) (j : Fin (k + 1) × Fin (d + 1)) =>
        (((m i : ℂ) - x₀) ^ (j.2 : ℕ) * (n i : ℂ) ^ (j.1 : ℕ))).det -
      (Matrix.of fun (i : Fin (k + 1) × Fin (d + 1)) (j : Fin (k + 1) × Fin (d + 1)) =>
        (((m i : ℂ) - x₀) ^ (j.2 : ℕ) * (F (m i : ℂ)) ^ (j.1 : ℕ))).det‖ ≤ 1 / 2 := by
  set D : ℕ := (k + 1) * (d + 1) with hD
  set R : ℝ := (x₀ : ℝ) / 2 with hR
  set B : ℝ := curveBF x₀ ℓ with hB
  have hx₀r : (2 : ℝ) ≤ x₀ := by exact_mod_cast hx₀
  have hR1 : 1 ≤ R := by rw [hR]; linarith
  have hB0 : 0 ≤ B := by
    rw [hB, curveBF]; positivity
  have hM1 : 1 ≤ B + 1 := by linarith
  have hM0 : 0 ≤ B + 1 := by linarith
  have hD1 : 1 ≤ D := by rw [hD]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hD1r : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hfac : (1 : ℝ) ≤ (D.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos D)
  -- the quantity `P`
  set P : ℝ := (D.factorial : ℝ) * D * k * R ^ (d * D) * (B + 1) ^ (k * D) with hP
  have hP1 : 1 ≤ P := by
    have h1 : 1 ≤ R ^ (d * D) := one_le_pow₀ hR1
    have h2 : 1 ≤ (B + 1) ^ (k * D) := one_le_pow₀ hM1
    have h3 : 1 ≤ (D.factorial : ℝ) * D := by nlinarith
    have h4 : 1 ≤ (D.factorial : ℝ) * D * k := by nlinarith
    have h5 : 1 ≤ (D.factorial : ℝ) * D * k * R ^ (d * D) := by nlinarith
    rw [hP]; nlinarith
  have hδP : δ * P ≤ 1 / 2 := by
    have hd : curveδ3 k d x₀ ℓ = (2 * P)⁻¹ := by
      rw [curveδ3, hP]; congr 1; ring
    rw [hd] at hδ
    have hP0 : 0 < P := by linarith
    calc δ * P ≤ (2 * P)⁻¹ * P := mul_le_mul_of_nonneg_right hδ hP0.le
      _ = 1 / 2 := by field_simp
  have hδ1 : δ ≤ 1 := by nlinarith
  -- point bounds
  have hmR : ∀ i, ‖(m i : ℂ) - x₀‖ ≤ R := by
    intro i
    have : ‖(m i : ℂ) - (x₀ : ℂ)‖ = |((m i : ℕ) : ℝ) - x₀| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; rfl
    rw [this]; exact hm i
  have hFmB : ∀ i, ‖F (m i : ℂ)‖ ≤ B := by
    intro i
    apply hF
    rw [mem_closedBall, dist_eq_norm]; exact hmR i
  have hnB : ∀ i, ‖(n i : ℂ)‖ ≤ B + 1 := by
    intro i
    have h := hFm i
    have : ‖(n i : ℂ)‖ ≤ ‖F (m i : ℂ)‖ + ‖F (m i : ℂ) - (n i : ℂ)‖ := by
      calc ‖(n i : ℂ)‖ = ‖F (m i : ℂ) - (F (m i : ℂ) - (n i : ℂ))‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    linarith [hFmB i]
  have hFB : ∀ i, ‖F (m i : ℂ)‖ ≤ B + 1 := fun i => by linarith [hFmB i]
  set E : ℝ := R ^ d * (B + 1) ^ k with hE
  set e : ℝ := R ^ d * (k * (B + 1) ^ (k - 1) * δ) with he
  have hE0 : 0 ≤ E := by positivity
  have hpowR : ∀ a : Fin (d + 1), R ^ (a : ℕ) ≤ R ^ d := fun a =>
    pow_le_pow_right₀ hR1 (Nat.lt_succ_iff.mp a.2)
  have hpowM : ∀ b : Fin (k + 1), (B + 1) ^ (b : ℕ) ≤ (B + 1) ^ k := fun b =>
    pow_le_pow_right₀ hM1 (Nat.lt_succ_iff.mp b.2)
  have hent : ∀ (u : Fin (k + 1) × Fin (d + 1) → ℂ) (i j : Fin (k + 1) × Fin (d + 1)),
      (∀ i, ‖u i‖ ≤ B + 1) →
      ‖((m i : ℂ) - x₀) ^ (j.2 : ℕ) * u i ^ (j.1 : ℕ)‖ ≤ E := by
    intro u i j hu
    rw [norm_mul, norm_pow, norm_pow]
    have h1 : ‖(m i : ℂ) - x₀‖ ^ (j.2 : ℕ) ≤ R ^ d :=
      (pow_le_pow_left₀ (norm_nonneg _) (hmR i) _).trans (hpowR j.2)
    have h2 : ‖u i‖ ^ (j.1 : ℕ) ≤ (B + 1) ^ k :=
      (pow_le_pow_left₀ (norm_nonneg _) (hu i) _).trans (hpowM j.1)
    rw [hE]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hdiff : ∀ i j : Fin (k + 1) × Fin (d + 1),
      ‖((m i : ℂ) - x₀) ^ (j.2 : ℕ) * (n i : ℂ) ^ (j.1 : ℕ)
        - ((m i : ℂ) - x₀) ^ (j.2 : ℕ) * (F (m i : ℂ)) ^ (j.1 : ℕ)‖ ≤ e := by
    intro i j
    rw [← mul_sub, norm_mul, norm_pow]
    have h1 : ‖(m i : ℂ) - x₀‖ ^ (j.2 : ℕ) ≤ R ^ d :=
      (pow_le_pow_left₀ (norm_nonneg _) (hmR i) _).trans (hpowR j.2)
    have hnf : ‖(n i : ℂ) - F (m i : ℂ)‖ ≤ δ := by
      rw [norm_sub_rev]; exact hFm i
    have h2 := curveP_pow_sub_le (n i : ℂ) (F (m i : ℂ)) j.1 (B + 1) δ hM0 (hnB i) (hFB i) hnf
    have h3 : (j.1 : ℕ) * (B + 1) ^ ((j.1 : ℕ) - 1) * δ ≤ k * (B + 1) ^ (k - 1) * δ := by
      have hb : ((j.1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp j.1.2
      have hp : (B + 1) ^ ((j.1 : ℕ) - 1) ≤ (B + 1) ^ (k - 1) :=
        pow_le_pow_right₀ hM1 (by have := j.1.2; omega)
      have : ((j.1 : ℕ) : ℝ) * (B + 1) ^ ((j.1 : ℕ) - 1) ≤ k * (B + 1) ^ (k - 1) :=
        mul_le_mul hb hp (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right this hδ0
    rw [he]
    exact mul_le_mul h1 (h2.trans h3) (norm_nonneg _) (by positivity)
  have hdet := curveP_det_sub_le
    (Matrix.of fun (i : Fin (k + 1) × Fin (d + 1)) (j : Fin (k + 1) × Fin (d + 1)) =>
        (((m i : ℂ) - x₀) ^ (j.2 : ℕ) * (n i : ℂ) ^ (j.1 : ℕ)))
    (Matrix.of fun (i : Fin (k + 1) × Fin (d + 1)) (j : Fin (k + 1) × Fin (d + 1)) =>
        (((m i : ℂ) - x₀) ^ (j.2 : ℕ) * (F (m i : ℂ)) ^ (j.1 : ℕ)))
    E e hE0 (fun i j => hent (fun i => (n i : ℂ)) i j hnB)
      (fun i j => hent (fun i => F (m i : ℂ)) i j hFB) hdiff
  have hcard : Fintype.card (Fin (k + 1) × Fin (d + 1)) = D := by
    simp [hD]
  rw [hcard] at hdet
  refine hdet.trans ?_
  -- final arithmetic
  have hpowE : E ^ (D - 1) * e ≤ k * R ^ (d * D) * (B + 1) ^ (k * D) * δ := by
    have hRp : R ^ (d * (D - 1)) * R ^ d = R ^ (d * D) := by
      rw [← pow_add]; congr 1
    have hMp : (B + 1) ^ (k * (D - 1)) * (B + 1) ^ (k - 1) ≤ (B + 1) ^ (k * D) := by
      rw [← pow_add]
      apply pow_le_pow_right₀ hM1
      obtain ⟨c, hc⟩ : ∃ c, D = c + 1 := ⟨D - 1, by omega⟩
      rw [hc]; simp [mul_add]
    have : E ^ (D - 1) * e = (R ^ (d * (D - 1)) * R ^ d) *
        ((B + 1) ^ (k * (D - 1)) * (B + 1) ^ (k - 1)) * (k * δ) := by
      rw [hE, he, mul_pow, ← pow_mul, ← pow_mul]; ring
    rw [this, hRp]
    have h0 : 0 ≤ R ^ (d * D) := by positivity
    calc R ^ (d * D) * ((B + 1) ^ (k * (D - 1)) * (B + 1) ^ (k - 1)) * (k * δ)
        ≤ R ^ (d * D) * (B + 1) ^ (k * D) * (k * δ) := by
          apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMp h0)
          positivity
      _ = _ := by ring
  have hfin : (D.factorial : ℝ) * D * (E ^ (D - 1) * e) ≤ δ * P := by
    calc (D.factorial : ℝ) * D * (E ^ (D - 1) * e)
        ≤ (D.factorial : ℝ) * D * (k * R ^ (d * D) * (B + 1) ^ (k * D) * δ) :=
          mul_le_mul_of_nonneg_left hpowE (by positivity)
      _ = δ * P := by rw [hP]; ring
  calc (D.factorial : ℝ) * D * E ^ (D - 1) * e = (D.factorial : ℝ) * D * (E ^ (D - 1) * e) := by
        ring
    _ ≤ 1 / 2 := hfin.trans hδP

end Singmaster.SqrtLog
