/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Statements
import Singmaster.LeftHalf

/-!
# Parameters of the window argument

The parameters of Lemma 7.2' and of the summation (W §7), with `k = 2` fixed. `L = log t` and
`a₀ = a₀(2)`.

* `mOne L = L / (log L)^{7/5}` is `M₁`; `M₀ = √L`.
* `c2 = e^{-2a₀ - 5/3} (8 a₀)^{-1/3}` and `rM L M = min (M / (4 a₀)) (c2 (M L)^{1/3})` is the
  window radius `r_M`.
* `dd L M = ⌊L / (a₀ M)⌋` is the degree `d`.
* `Regime Λ L M x₀` is the standing assumption of the window lemma: `log L ≥ Λ`,
  `√L ≤ M ≤ M₁`, `x₀ ∈ [M, 2M]`. Every parameter fact used in Lemma 7.2' holds in
  `Regime Λ L M x₀` for `Λ` large enough (`ParameterFacts`, `Precision`, `Radius`).
-/

namespace Singmaster.SqrtLog

/-- `M₁ = L / (log L)^{7/5}`. -/
noncomputable def mOne (L : ℝ) : ℝ := L / Real.log L ^ ((7 : ℝ) / 5)

/-- `c₂ = e^{-2a₀ - 5/3} (8 a₀)^{-1/3}` with `a₀ = a₀(2)`. -/
noncomputable def c2 : ℝ := Real.exp (-2 * a0 2 - 5 / 3) * (8 * a0 2) ^ (-(1 : ℝ) / 3)

/-- The window radius `r_M = min (M / (4a₀)) (c₂ (M L)^{1/3})`. -/
noncomputable def rM (L M : ℝ) : ℝ := min (M / (4 * a0 2)) (c2 * (M * L) ^ ((1 : ℝ) / 3))

/-- The degree `d = ⌊L / (a₀ M)⌋`. -/
noncomputable def dd (L M : ℝ) : ℕ := ⌊L / (a0 2 * M)⌋₊

/-- `L > 1` and `log L ≥ Λ`. -/
structure RegimeL (Λ L : ℝ) : Prop where
  one_lt : 1 < L
  lam_ge : Λ ≤ Real.log L

/-- `RegimeL` and `M ∈ [√L, M₁]`. -/
structure RegimeM (Λ L M : ℝ) : Prop extends RegimeL Λ L where
  sqrt_le : Real.sqrt L ≤ M
  le_mOne : M ≤ mOne L

/-- `RegimeM` and an integer `x₀ ∈ [M, 2M]`. -/
structure Regime (Λ L M : ℝ) (x₀ : ℕ) : Prop extends RegimeM Λ L M where
  le_x₀ : M ≤ x₀
  x₀_le : (x₀ : ℝ) ≤ 2 * M

theorem RegimeL.mono {Λ Λ' L : ℝ} (h : Λ ≤ Λ') (hr : RegimeL Λ' L) : RegimeL Λ L :=
  ⟨hr.one_lt, h.trans hr.lam_ge⟩

theorem RegimeM.mono {Λ Λ' L M : ℝ} (h : Λ ≤ Λ') (hr : RegimeM Λ' L M) : RegimeM Λ L M :=
  ⟨hr.toRegimeL.mono h, hr.sqrt_le, hr.le_mOne⟩

theorem Regime.mono {Λ Λ' L M : ℝ} {x₀ : ℕ} (h : Λ ≤ Λ') (hr : Regime Λ' L M x₀) :
    Regime Λ L M x₀ :=
  ⟨hr.toRegimeM.mono h, hr.le_x₀, hr.x₀_le⟩

theorem a0_two_ge : 440 ≤ a0 2 := by
  have h1 : (44 : ℝ) ≤ 44 ^ ((2 : ℝ) * (2 : ℕ) + 3 / 2) := by
    calc (44 : ℝ) = 44 ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (1 : ℝ) ≤ Real.exp (43 / 4 * (2 : ℕ) + 11 / 2) := Real.one_le_exp (by norm_num)
  unfold a0
  have h3 : (16 * ((2 : ℕ) : ℝ) + 12) = 44 := by norm_num
  rw [h3]
  nlinarith

theorem c2_pos : 0 < c2 := by
  have : 0 < a0 2 := by linarith [a0_two_ge]
  unfold c2
  positivity

theorem rM_pos {L M : ℝ} (hL : 0 < L) (hM : 0 < M) : 0 < rM L M := by
  have : 0 < a0 2 := by linarith [a0_two_ge]
  unfold rM
  exact lt_min (by positivity) (mul_pos c2_pos (Real.rpow_pos_of_pos (by positivity) _))

theorem rM_le_div (L M : ℝ) : rM L M ≤ M / (4 * a0 2) := min_le_left _ _

theorem rM_le_self {L M : ℝ} (hM : 0 ≤ M) : rM L M ≤ M := by
  have : 1 ≤ 4 * a0 2 := by linarith [a0_two_ge]
  exact (rM_le_div L M).trans (div_le_self hM this)

end Singmaster.SqrtLog
