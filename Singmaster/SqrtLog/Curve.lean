/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Curve.Schwarz
import Singmaster.SqrtLog.Curve.Kernel
import Singmaster.SqrtLog.Curve.Divisibility
import Singmaster.SqrtLog.Curve.Perturbation
import Singmaster.SqrtLog.Curve.Arithmetic

/-!
# Proposition 4.1': `CurveStatement`

W Proposition 4.1 with the radius gain `ρ_G`. Put `ι = Fin (k+1) × Fin (d+1)` (so `#ι = D`) and,
for integer points `(n_i, m_i)`, `Δ₀ = det [(m_i - x₀)^a n_i^b]`,
`Δ̃₀ = det [(m_i - x₀)^a F(m_i)^b]` (columns `(b, a)`).

* `curveG_dvd_det` (`Curve.Divisibility`): `G ∣ Δ₀`.
* `curve_schwarz` (`Curve.Schwarz`) and `curve_arith` (`Curve.Arithmetic`): `|Δ̃₀| ≤ G / 3`.
* `curve_perturb` (`Curve.Perturbation`): `|Δ₀ - Δ̃₀| ≤ 1 / 2`.

Hence `|Δ₀| < G`, so `Δ₀ = 0` (`curve_det_zero`). Every `D × D` determinant of the matrix of
monomials `(m - x₀)^a n^b` over `T` vanishes, so it has a nonzero kernel vector
(`curve_exists_kernel`, `Curve.Kernel`), which is the family of polynomials `A_b` (`curve`).
-/

namespace Singmaster.SqrtLog

open Metric Polynomial

/-- All `D × D` determinants `det [(m_i - x₀)^a n_i^b]` of near-integer points vanish. -/
theorem curve_det_zero (k d x₀ : ℕ) (ℓ δ r : ℝ) (F : ℂ → ℂ) (hk : 1 ≤ k) (hx₀ : 2 ≤ x₀)
    (hD : 12 ≤ (k + 1) * (d + 1)) (hℓ : 0 ≤ ℓ)
    (hHolo : HoloOn F (closedBall (x₀ : ℂ) ((x₀ : ℝ) / 2)))
    (hF : ∀ z ∈ closedBall (x₀ : ℂ) ((x₀ : ℝ) / 2), ‖F z‖ ≤ curveBF x₀ ℓ)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ curveδ3 k d x₀ ℓ)
    (hr : r ≤ min ((x₀ : ℝ) / 4) (curveRW k d x₀ ℓ * curveRhoG k d))
    (n m : Fin (k + 1) × Fin (d + 1) → ℕ) (hm : ∀ i, |((m i : ℕ) : ℝ) - x₀| ≤ r)
    (hFm : ∀ i, ‖F ((m i : ℕ) : ℂ) - ((n i : ℕ) : ℂ)‖ ≤ δ) :
    (Matrix.of fun (i : Fin (k + 1) × Fin (d + 1)) (j : Fin (k + 1) × Fin (d + 1)) =>
      (((m i : ℂ) - x₀) ^ (j.2 : ℕ) * (n i : ℂ) ^ (j.1 : ℕ))).det = 0 := by
  have hx₀' : (2 : ℝ) ≤ x₀ := by exact_mod_cast hx₀
  have hR : (0 : ℝ) < (x₀ : ℝ) / 2 := by linarith
  have hG : 0 < curveG k d :=
    pow_pos (Finset.prod_pos fun a _ => Nat.factorial_pos a) _
  have hGR : (0 : ℝ) < (curveG k d : ℝ) := by exact_mod_cast hG
  have hRW : 0 < curveRW k d x₀ ℓ := by
    unfold curveRW
    exact mul_pos (Real.rpow_pos_of_pos hR _) (Real.exp_pos _)
  have hρ : 0 < curveRhoG k d := by
    unfold curveRhoG
    exact Real.rpow_pos_of_pos hGR _
  set r' : ℝ := min ((x₀ : ℝ) / 4) (curveRW k d x₀ ℓ * curveRhoG k d) with hr'
  have hr'0 : 0 < r' := lt_min (by linarith) (mul_pos hRW hρ)
  have hr'R : r' ≤ (x₀ : ℝ) / 2 := (min_le_left _ _).trans (by linarith)
  have hr'2 : r' ≤ curveRW k d x₀ ℓ * curveRhoG k d := min_le_right _ _
  have hmr' : ∀ i, |((m i : ℕ) : ℝ) - x₀| ≤ r' := fun i => (hm i).trans hr
  have hmR : ∀ i, |((m i : ℕ) : ℝ) - x₀| ≤ (x₀ : ℝ) / 2 := fun i => (hmr' i).trans hr'R
  -- the perturbation
  have hpert := curve_perturb k d x₀ ℓ δ F hk hx₀ hF hδ0 hδ n m hmR hFm
  -- divisibility
  obtain ⟨z, hz⟩ := curveG_dvd_det k d x₀ n m
  -- the analytic bound
  have hSchwarz := curve_schwarz hr'0 hr'R (x := (x₀ : ℂ))
    (f := fun (j : Fin (k + 1) × Fin (d + 1)) (u : ℂ) => (u - x₀) ^ (j.2 : ℕ) * F u ^ (j.1 : ℕ))
    (M := fun j => ((x₀ : ℝ) / 2) ^ (j.2 : ℕ) * curveBF x₀ ℓ ^ (j.1 : ℕ))
    (p := fun i => ((m i : ℕ) : ℂ))
    (fun j => by
      obtain ⟨V, hVo, hV, hdiff⟩ := hHolo
      exact ((DifferentiableOn.pow (differentiableOn_id.sub_const _) _).mul
        ((hdiff.mono hV).pow _)))
    (fun j u hu => by
      rw [norm_mul, norm_pow, norm_pow]
      have h1 : ‖u - (x₀ : ℂ)‖ ≤ (x₀ : ℝ) / 2 := by simpa [dist_eq_norm] using hu
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 _)
        (pow_le_pow_left₀ (norm_nonneg _) (hF u hu) _) (by positivity) (by positivity))
    (fun i => by
      rw [mem_closedBall, dist_eq_norm]
      have : (((m i : ℕ) : ℂ) - (x₀ : ℂ)) = ((((m i : ℕ) : ℝ) - x₀ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs]
      exact hmr' i)
  simp only [Fintype.card_prod, Fintype.card_fin] at hSchwarz
  have harith := curve_arith k d x₀ ℓ r' hk hx₀ hD hℓ hr'0 hr'2
  have hT : ‖(Matrix.of fun (i : Fin (k + 1) × Fin (d + 1)) (j : Fin (k + 1) × Fin (d + 1)) =>
      (((m i : ℂ) - x₀) ^ (j.2 : ℕ) * (F (m i : ℂ)) ^ (j.1 : ℕ))).det‖ ≤
        (curveG k d : ℝ) / 3 := hSchwarz.trans (Eq.trans_le (by ring) harith)
  -- combine
  set Δ := (Matrix.of fun (i : Fin (k + 1) × Fin (d + 1)) (j : Fin (k + 1) × Fin (d + 1)) =>
      (((m i : ℂ) - x₀) ^ (j.2 : ℕ) * (n i : ℂ) ^ (j.1 : ℕ))).det with hΔ
  have hlt : ‖Δ‖ < (curveG k d : ℝ) := by
    have h1 := norm_sub_norm_le Δ (Matrix.of fun (i : Fin (k + 1) × Fin (d + 1))
      (j : Fin (k + 1) × Fin (d + 1)) => (((m i : ℂ) - x₀) ^ (j.2 : ℕ) *
        (F (m i : ℂ)) ^ (j.1 : ℕ))).det
    have hG1 : (1 : ℝ) ≤ (curveG k d : ℝ) := by exact_mod_cast hG
    linarith
  rw [hz] at hlt ⊢
  have hz0 : z = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ ‖(z : ℂ)‖ := by
      rw [show ‖(z : ℂ)‖ = |(z : ℝ)| by simp]
      exact_mod_cast Int.one_le_abs hne
    rw [norm_mul, Complex.norm_natCast] at hlt
    nlinarith [hGR]
  rw [hz0]
  simp

/-- **W Proposition 4.1 with the integer-valued-basis gain.** -/
theorem curve : CurveStatement := by
  intro k d x₀ ℓ δ r F T hk hx₀ hD hℓ hHolo hF hδ0 hδ hr hT
  classical
  let row : T → Fin (k + 1) × Fin (d + 1) → ℂ := fun p j =>
    (((p.1.2 : ℕ) : ℂ) - x₀) ^ (j.2 : ℕ) * ((p.1.1 : ℕ) : ℂ) ^ (j.1 : ℕ)
  obtain ⟨v, hv0, hv⟩ := curve_exists_kernel row fun s =>
    curve_det_zero k d x₀ ℓ δ r F hk hx₀ hD hℓ hHolo hF hδ0 hδ hr (fun i => (s i).1.1)
      (fun i => (s i).1.2) (fun i => (hT _ (s i).2).1) fun i => (hT _ (s i).2).2
  let P : Fin (k + 1) → ℂ[X] := fun b => ∑ a : Fin (d + 1), C (v (b, a)) * X ^ (a : ℕ)
  refine ⟨fun b => (P b).comp (X - C (x₀ : ℂ)), fun b => ?_, ?_, fun p hp => ?_⟩
  · rw [natDegree_comp, natDegree_X_sub_C, mul_one]
    refine natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 a.2)
  · obtain ⟨⟨b, a⟩, hj⟩ := Function.ne_iff.1 hv0
    refine ⟨b, fun h0 => hj ?_⟩
    have h1 : P b = 0 := by
      have := congrArg (fun q : ℂ[X] => q.comp (X + C (x₀ : ℂ))) h0
      simpa [Polynomial.comp_assoc] using this
    have h2 := congrArg (fun q : ℂ[X] => q.coeff (a : ℕ)) h1
    simpa [P, finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using h2
  · have h1 := hv ⟨p, hp⟩
    rw [← h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [eval_comp, eval_sub, eval_X, eval_C, P, eval_finsetSum, eval_mul, eval_pow, row]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring

end Singmaster.SqrtLog
