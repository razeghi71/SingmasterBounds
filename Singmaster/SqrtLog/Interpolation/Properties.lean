/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Interpolation.Holomorphy
import Singmaster.SqrtLog.Interpolation.Binet
import Singmaster.SqrtLog.Interpolation.ContractionOnOmega

/-!
# Properties (b), (c), (d) of the interpolating function

`F(z) = (z - 1)/2 + e^{g(z) + v(z)}`, `μ(u) = u lg(1/u) + Log u + 1`, `κ(u) = μ(u) + v(1/u)`,
where `v = v_K` is an iterate of `Φ_z`. Only `|v| ≤ q ≤ 1/x₀` and the bounds on `g` are used
(W Prop. 3.1 (b), (c), (d)).
-/

namespace Singmaster.SqrtLog

open Metric

/-- `F(z) = (z - 1)/2 + e^{g(z) + v(z)}`. -/
noncomputable def interpF (L : ℝ) (lg : ℂ → ℂ) (N K : ℕ) (z : ℂ) : ℂ :=
  (z - 1) / 2 + Complex.exp (interpG L lg z + interpIter L lg N K z)

/-- `μ(u) = u lg(1/u) + Log u + 1`. -/
noncomputable def interpMu (lg : ℂ → ℂ) (u : ℂ) : ℂ := u * lg u⁻¹ + Complex.log u + 1

/-- `κ(u) = μ(u) + v(1/u)`. -/
noncomputable def interpKappa (L : ℝ) (lg : ℂ → ℂ) (N K : ℕ) (u : ℂ) : ℂ :=
  interpMu lg u + interpIter L lg N K u⁻¹

/-- The set of `u` with `1/u ∈ Ω`. -/
def interpOmegaInv (x₀ : ℕ) : Set ℂ := {u | u ≠ 0 ∧ u⁻¹ ∈ interpOmega x₀}

theorem isOpen_interpOmegaInv (x₀ : ℕ) : IsOpen (interpOmegaInv x₀) := by
  have h : ContinuousOn (fun u : ℂ => u⁻¹) {u : ℂ | u ≠ 0} :=
    continuousOn_inv₀
  exact h.isOpen_inter_preimage isOpen_ne (isOpen_interpOmega x₀)

theorem interp_inv_re_pos {x₀ : ℕ} {u : ℂ} (hu : u ∈ interpOmegaInv x₀) : 0 < u.re := by
  have h := interpOmega_re_pos hu.2
  rw [Complex.inv_re] at h
  have hn : 0 < Complex.normSq u := Complex.normSq_pos.2 hu.1
  exact (div_pos_iff_of_pos_right hn).1 h

theorem interp_inv_mem_omega {x₀ : ℕ} (hx : (1 : ℝ) ≤ x₀) {u : ℂ}
    (hu : u ∈ closedBall ((x₀ : ℂ)⁻¹) (((x₀ : ℝ))⁻¹ / 2)) : u ∈ interpOmegaInv x₀ := by
  have hx0 : (0 : ℝ) < x₀ := by linarith
  set e : ℝ := ((x₀ : ℝ))⁻¹ with he
  have he0 : 0 < e := inv_pos.2 hx0
  have hxe : (x₀ : ℝ) * e = 1 := by rw [he]; field_simp
  rw [mem_closedBall, dist_eq_norm] at hu
  have hsq : (u.re - e) ^ 2 + u.im ^ 2 ≤ (e / 2) ^ 2 := by
    have h1 : ‖u - (x₀ : ℂ)⁻¹‖ ^ 2 ≤ (e / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
    have h2 : ‖u - (x₀ : ℂ)⁻¹‖ ^ 2 = (u.re - e) ^ 2 + u.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have : ((x₀ : ℂ)⁻¹) = ((e : ℝ) : ℂ) := by rw [he]; push_cast; rfl
      rw [this]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im]
      ring
    linarith
  have hre : e / 2 ≤ u.re := by nlinarith [sq_nonneg u.im, sq_nonneg (u.re - e)]
  have hre0 : 0 < u.re := by linarith
  have hu0 : u ≠ 0 := by
    intro h; rw [h] at hre0; simp at hre0
  have hn : 0 < Complex.normSq u := Complex.normSq_pos.2 hu0
  refine ⟨hu0, ?_, ?_⟩
  · rw [Complex.inv_re, lt_div_iff₀ hn, Complex.normSq_apply]
    have h3 : u.re * u.re + u.im * u.im ≤ 2 * u.re * e - 3 / 4 * e ^ 2 := by nlinarith
    have : (x₀ : ℝ) / 3 * (u.re * u.re + u.im * u.im) < u.re := by
      have : (x₀ : ℝ) / 3 * (u.re * u.re + u.im * u.im) ≤
          (x₀ : ℝ) / 3 * (2 * u.re * e - 3 / 4 * e ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h4 : (x₀ : ℝ) / 3 * (2 * u.re * e - 3 / 4 * e ^ 2) = 2 / 3 * u.re - e / 4 := by
        have : (x₀ : ℝ) * e ^ 2 = e := by rw [pow_two, ← mul_assoc, hxe, one_mul]
        nlinarith [hxe, this]
      linarith
    exact this
  · rw [norm_inv]
    have hnu : e / 2 ≤ ‖u‖ := hre.trans (Complex.re_le_norm u)
    have : ‖u‖⁻¹ ≤ 2 * x₀ := by
      rw [inv_le_comm₀ (by linarith) (by positivity)]
      have : (2 * (x₀ : ℝ))⁻¹ = e / 2 := by rw [he]; field_simp
      rw [this]; exact hnu
    linarith

theorem interp_closedBall_subset {x₀ : ℕ} (hx : (1 : ℝ) ≤ x₀) :
    closedBall (x₀ : ℂ) ((x₀ : ℝ) / 2) ⊆ interpOmega x₀ := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  have h1 : |z.re - x₀| ≤ (x₀ : ℝ) / 2 := by
    have := Complex.abs_re_le_norm (z - x₀)
    simp only [Complex.sub_re, Complex.natCast_re] at this
    exact this.trans hz
  have h2 : ‖z‖ ≤ ‖z - x₀‖ + ‖(x₀ : ℂ)‖ := by
    have := norm_add_le (z - x₀) (x₀ : ℂ)
    simpa using this
  rw [Complex.norm_natCast] at h2
  refine ⟨?_, ?_⟩
  · have := (abs_le.1 h1).1
    linarith
  · linarith

section props

variable {L : ℝ} {lg : ℂ → ℂ} {x₀ N K : ℕ} {q : ℝ}

theorem interp_iter_norm_le
    (hq : ∀ z ∈ interpOmega x₀, ∑ j ∈ Finset.Icc 1 N,
      2 * (j : ℝ) * Real.exp (2 * j) * ‖interpA L lg j z‖ ≤ q) (hq1 : q ≤ 1)
    (hK : 1 ≤ K) {z : ℂ} (hz : z ∈ interpOmega x₀) : ‖interpIter L lg N K z‖ ≤ q := by
  rw [interpIter_eq_iterSeq]
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  exact norm_iterPhi_le (hq z hz) (norm_iterSeq_le hq1 (hq z hz) k)

/-- (b) -/
theorem interpF_norm_le
    (hlg : ∀ z : ℂ, 0 < z.re → 1 ≤ ‖z‖ → ‖lg z - stirlingSigma z‖ ≤ 1 / ‖z‖)
    {ℓ : ℝ} (hx : (1000 : ℝ) ≤ x₀) (hℓ : 0 ≤ ℓ) (hL : L = ℓ * x₀)
    (hq : ∀ z ∈ interpOmega x₀, ∑ j ∈ Finset.Icc 1 N,
      2 * (j : ℝ) * Real.exp (2 * j) * ‖interpA L lg j z‖ ≤ q) (hq4 : q ≤ 1 / 4)
    (hK : 1 ≤ K) {z : ℂ} (hz : z ∈ closedBall (x₀ : ℂ) ((x₀ : ℝ) / 2)) :
    ‖interpF L lg N K z‖ ≤ curveBF x₀ ℓ := by
  have hΩ := interp_closedBall_subset (by linarith) hz
  have hv := interp_iter_norm_le hq (by linarith) hK hΩ
  have hg := interp_re_g_upper hlg hx hℓ hL hz
  have hzn : ‖z‖ ≤ 3 * (x₀ : ℝ) / 2 := by
    rw [mem_closedBall, dist_eq_norm] at hz
    have := norm_add_le (z - x₀) (x₀ : ℂ)
    simp only [sub_add_cancel, Complex.norm_natCast] at this
    linarith
  have hzn1 : 1 ≤ ‖z‖ := by
    have := Complex.re_le_norm z
    have := hΩ.1
    linarith
  have hre : (interpG L lg z + interpIter L lg N K z).re ≤ 2 * ℓ + Real.log ‖z‖ := by
    have := (Complex.re_le_norm (interpIter L lg N K z))
    rw [Complex.add_re]
    linarith
  have h1 : ‖Complex.exp (interpG L lg z + interpIter L lg N K z)‖ ≤ ‖z‖ * Real.exp (2 * ℓ) := by
    rw [Complex.norm_exp]
    calc Real.exp (interpG L lg z + interpIter L lg N K z).re
        ≤ Real.exp (2 * ℓ + Real.log ‖z‖) := Real.exp_le_exp.2 hre
      _ = ‖z‖ * Real.exp (2 * ℓ) := by
        rw [Real.exp_add, Real.exp_log (by linarith)]; ring
  have h2 : ‖(z - 1) / 2‖ ≤ (‖z‖ + 1) / 2 := by
    rw [norm_div]
    have := norm_sub_le z 1
    simp only [norm_one, Complex.norm_ofNat] at this ⊢
    linarith
  have he : 1 ≤ Real.exp (2 * ℓ) := Real.one_le_exp (by linarith)
  unfold interpF curveBF
  calc ‖(z - 1) / 2 + Complex.exp (interpG L lg z + interpIter L lg N K z)‖
      ≤ ‖(z - 1) / 2‖ + ‖Complex.exp (interpG L lg z + interpIter L lg N K z)‖ := norm_add_le _ _
    _ ≤ (‖z‖ + 1) / 2 + ‖z‖ * Real.exp (2 * ℓ) := add_le_add h2 h1
    _ ≤ 3 * x₀ * Real.exp (2 * ℓ) := by nlinarith

/-- (c) -/
theorem interpF_inv_eq {u : ℂ} (hu : u ≠ 0) :
    interpF L lg N K u⁻¹ = u⁻¹ * ((1 - u) / 2 +
      Complex.exp ((L : ℂ) * u + interpKappa L lg N K u) / Complex.exp 1) := by
  unfold interpF interpKappa interpMu interpG
  have h1 : ((L : ℂ) + lg u⁻¹) / u⁻¹ + interpIter L lg N K u⁻¹ =
      ((L : ℂ) * u + (u * lg u⁻¹ + Complex.log u + 1 + interpIter L lg N K u⁻¹)) -
        Complex.log u - 1 := by
    field_simp
    ring
  rw [h1, Complex.exp_sub, Complex.exp_sub, Complex.exp_log hu]
  field_simp

theorem differentiableOn_interpF (hd : DifferentiableOn ℂ lg {z : ℂ | 0 < z.re}) :
    DifferentiableOn ℂ (interpF L lg N K) (interpOmega x₀) := by
  unfold interpF
  refine DifferentiableOn.add ?_ ?_
  · exact (differentiableOn_id.sub_const 1).div_const 2
  · exact ((differentiableOn_interpG hd).add (differentiableOn_interpIter hd N K)).cexp

theorem differentiableOn_interpKappa (hd : DifferentiableOn ℂ lg {z : ℂ | 0 < z.re}) :
    DifferentiableOn ℂ (interpKappa L lg N K) (interpOmegaInv x₀) := by
  have hinv : DifferentiableOn ℂ (fun u : ℂ => u⁻¹) (interpOmegaInv x₀) :=
    differentiableOn_inv.mono fun u hu => hu.1
  have h1 : DifferentiableOn ℂ (fun u => lg u⁻¹) (interpOmegaInv x₀) :=
    hd.comp hinv fun u hu => interpOmega_re_pos hu.2
  have h2 : DifferentiableOn ℂ (fun u : ℂ => Complex.log u) (interpOmegaInv x₀) := fun u hu =>
    (Complex.differentiableAt_log
      (Complex.mem_slitPlane_iff.2 (Or.inl (interp_inv_re_pos hu)))).differentiableWithinAt
  have h3 : DifferentiableOn ℂ (fun u => interpIter L lg N K u⁻¹) (interpOmegaInv x₀) :=
    (differentiableOn_interpIter hd N K).comp hinv fun u hu => hu.2
  unfold interpKappa interpMu
  exact ((differentiableOn_id.mul h1).add h2 |>.add_const 1).add h3

/-- (d) -/
theorem interpKappa_sub_le
    (hlg : ∀ z : ℂ, 0 < z.re → 1 ≤ ‖z‖ → ‖lg z - stirlingSigma z‖ ≤ 1 / ‖z‖)
    {ℓ : ℝ} (hx : Real.exp 30 ≤ (x₀ : ℝ))
    (hq : ∀ z ∈ interpOmega x₀, ∑ j ∈ Finset.Icc 1 N,
      2 * (j : ℝ) * Real.exp (2 * j) * ‖interpA L lg j z‖ ≤ q) (hq4 : q ≤ 1 / 4)
    (hqx : q ≤ 1 / (x₀ : ℝ)) (hK : 1 ≤ K) {u : ℂ}
    (hu : u ∈ closedBall ((x₀ : ℂ)⁻¹) (((x₀ : ℝ))⁻¹ / 2)) :
    ‖interpKappa L lg N K u - interpKappa L lg N K (x₀ : ℂ)⁻¹‖ ≤
      2 * (Real.log x₀ + 4) / x₀ + 2 * Real.exp (-ℓ / 5) := by
  have hx1000 : (1000 : ℝ) ≤ x₀ := interp_exp30_ge.trans hx
  have hlogx : (30 : ℝ) ≤ Real.log x₀ := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact hx
  have hx0 : (0 : ℝ) < x₀ := by linarith
  have hc : (x₀ : ℂ)⁻¹ ∈ closedBall ((x₀ : ℂ)⁻¹) (((x₀ : ℝ))⁻¹ / 2) :=
    mem_closedBall_self (by positivity)
  have hu' := interp_inv_mem_omega (by linarith) hu
  have hc' := interp_inv_mem_omega (by linarith) hc
  have e1 := interp_mu_bound hlg hx1000 hu
  have e2 := interp_mu_bound hlg hx1000 hc
  have e3 := interp_iter_norm_le hq (by linarith) hK hu'.2
  have e4 := interp_iter_norm_le hq (by linarith) hK hc'.2
  have hexp : 0 ≤ Real.exp (-ℓ / 5) := (Real.exp_pos _).le
  have key : ‖interpKappa L lg N K u - interpKappa L lg N K (x₀ : ℂ)⁻¹‖ ≤
      (9 + 3 / 4 * Real.log x₀) / x₀ + (9 + 3 / 4 * Real.log x₀) / x₀ + q + q := by
    unfold interpKappa interpMu at *
    set A := u * lg u⁻¹ + Complex.log u + 1
    set B := (x₀ : ℂ)⁻¹ * lg (x₀ : ℂ)⁻¹⁻¹ + Complex.log (x₀ : ℂ)⁻¹ + 1
    calc ‖A + interpIter L lg N K u⁻¹ - (B + interpIter L lg N K (x₀ : ℂ)⁻¹⁻¹)‖
        = ‖(A + interpIter L lg N K u⁻¹) + -(B + interpIter L lg N K (x₀ : ℂ)⁻¹⁻¹)‖ := by
          rw [sub_eq_add_neg]
      _ ≤ ‖A + interpIter L lg N K u⁻¹‖ + ‖-(B + interpIter L lg N K (x₀ : ℂ)⁻¹⁻¹)‖ :=
          norm_add_le _ _
      _ ≤ (‖A‖ + ‖interpIter L lg N K u⁻¹‖) +
          (‖B‖ + ‖interpIter L lg N K (x₀ : ℂ)⁻¹⁻¹‖) := by
          rw [norm_neg]; exact add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ ≤ _ := by linarith
  have h30 : 2 * (9 + 3 / 4 * Real.log x₀) / x₀ + 2 / (x₀ : ℝ) ≤ 2 * (Real.log x₀ + 4) / x₀ := by
    rw [← add_div, div_le_div_iff_of_pos_right hx0]
    linarith
  have hq2 : q + q ≤ 2 / (x₀ : ℝ) := by
    have : 2 / (x₀ : ℝ) = 1 / x₀ + 1 / x₀ := by ring
    linarith
  have : (9 + 3 / 4 * Real.log x₀) / x₀ + (9 + 3 / 4 * Real.log x₀) / x₀ =
      2 * (9 + 3 / 4 * Real.log x₀) / x₀ := by ring
  linarith

theorem interpKappa_center_le
    (hlg : ∀ z : ℂ, 0 < z.re → 1 ≤ ‖z‖ → ‖lg z - stirlingSigma z‖ ≤ 1 / ‖z‖)
    (hx : Real.exp 30 ≤ (x₀ : ℝ))
    (hq : ∀ z ∈ interpOmega x₀, ∑ j ∈ Finset.Icc 1 N,
      2 * (j : ℝ) * Real.exp (2 * j) * ‖interpA L lg j z‖ ≤ q) (hq4 : q ≤ 1 / 4)
    (hK : 1 ≤ K) :
    ‖interpKappa L lg N K (x₀ : ℂ)⁻¹‖ ≤ 1 := by
  have hx1000 : (1000 : ℝ) ≤ x₀ := interp_exp30_ge.trans hx
  have hx0 : (0 : ℝ) < x₀ := by linarith
  have hc : (x₀ : ℂ)⁻¹ ∈ closedBall ((x₀ : ℂ)⁻¹) (((x₀ : ℝ))⁻¹ / 2) :=
    mem_closedBall_self (by positivity)
  have hc' := interp_inv_mem_omega (by linarith) hc
  have e2 := interp_mu_bound hlg hx1000 hc
  have e4 := interp_iter_norm_le hq (by linarith) hK hc'.2
  have hlog : Real.log x₀ ≤ x₀ / 2 := by
    have h1 := Real.log_le_sub_one_of_pos (x := (x₀ : ℝ) / 2) (by positivity)
    rw [Real.log_div hx0.ne' (by norm_num)] at h1
    have := Real.log_two_lt_d9
    linarith
  unfold interpKappa interpMu at *
  refine (norm_add_le _ _).trans ?_
  have : (9 + 3 / 4 * Real.log x₀) / x₀ ≤ 1 / 2 := by
    rw [div_le_iff₀ hx0]; linarith
  have h2 : q ≤ 1 / 2 := by linarith
  linarith

end props

end Singmaster.SqrtLog
