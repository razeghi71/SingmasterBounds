/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib

/-!
# Interface statements for the bound `N t ≤ C (log t) ^ (1/2)`

The proof of `N t ≤ C √(log t)` follows B. Whitmore (preprint hexagon:2611.00106, "W" below;
numbering as in W) with `k = 2` and three modifications:

* Proposition 3.1': W Proposition 3.1 with the series defining `F` truncated after
  `N = ⌊x₀/8⌋ + ⌈ℓ²⌉` terms instead of `⌊x₀/8⌋`. This gives the precision `|F(m) - n| ≤ e^{-ℓ³}`
  instead of `e^{-L/8}`, and needs bounds for Bernoulli polynomials in every degree.
* Proposition 4.1': W Proposition 4.1 with the radius enlarged by the factor `ρ_G = G^{1/W}`,
  `G = (∏_{a ≤ d} a!)^{k+1}`, `W = D (D - 1) / 2`: every interpolation determinant
  `det [(m_i - x₀)^a n_i^b]` of integer points is divisible by `G`, so it vanishes as soon as its
  absolute value is below `G`.
* Lemma 7.2': the window lemma with radius `r_M = min (M / (4 a₀)) (c₂ (M L)^{1/3})` for every
  `M ∈ [√L, M₁]`. With the precision `e^{-ℓ³}`, W's condition (7.2), which fails near `M = √L`,
  is not needed.

The analytic components are `def … : Prop`s, each proved in its own directory; the assembly is
`Singmaster.SqrtLog.Assembly`.

* `StirlingStatement`: W Lemma 2.1 (a holomorphic `log Γ(z+1)` with the Binet bound), proved in
  `Singmaster.SqrtLog.Stirling`. It is only needed to prove `InterpolatingStatement`.
* `InterpolatingStatement`: Proposition 3.1', proved in `Singmaster.SqrtLog.Interpolation`.
* `CurveStatement`: Proposition 4.1', proved in `Singmaster.SqrtLog.Curve`.
* `ZeroEstimateStatement`: W Proposition 6.1 (the zero estimate), unchanged, proved in
  `Singmaster.SqrtLog.ZeroEstimate`.

Conventions. "Holomorphic on a closed set" is as in W §1.3: differentiable on an open set
containing it (`HoloOn`). `D(c, r)` is `Metric.closedBall c r`. All integers `(n, m)` are
natural numbers, `t = C(n, m)` with `2 m ≤ n`, i.e. `(n, m)` lies in `S(t)` of W §1.3.
-/

namespace Singmaster.SqrtLog

open Metric Polynomial

/-- Holomorphic on a (closed) set `S`: differentiable on an open set containing `S`. -/
def HoloOn (f : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∃ V : Set ℂ, IsOpen V ∧ S ⊆ V ∧ DifferentiableOn ℂ f V

/-- `σ(z) = (z + 1/2) Log z - z + (1/2) log (2π)` of W Lemma 2.1. -/
noncomputable def stirlingSigma (z : ℂ) : ℂ :=
  (z + 1 / 2) * Complex.log z - z + (1 / 2 : ℂ) * (Real.log (2 * Real.pi) : ℂ)

/-- **W Lemma 2.1** (Stirling, via Binet / Gudermann). There is a function `lg`, holomorphic on
`Re z > 0`, equal to `log m!` at every positive integer `m` (so it is `log Γ(z+1)`), with
`|lg z - σ z| ≤ 1/|z|` for `Re z > 0` and `|z| ≥ 1`. -/
def StirlingStatement : Prop :=
  ∃ lg : ℂ → ℂ, DifferentiableOn ℂ lg {z : ℂ | 0 < z.re} ∧
    (∀ m : ℕ, 1 ≤ m → lg (m : ℂ) = (Real.log (m.factorial) : ℂ)) ∧
    ∀ z : ℂ, 0 < z.re → 1 ≤ ‖z‖ → ‖lg z - stirlingSigma z‖ ≤ 1 / ‖z‖

/-- `BF = 3 x₀ e^{2ℓ}`, the bound for `F` on `D(x₀, x₀/2)` (W Prop. 3.1(b), 4.1). -/
noncomputable def curveBF (x₀ : ℕ) (ℓ : ℝ) : ℝ := 3 * x₀ * Real.exp (2 * ℓ)

/-- `r_W = R^{k/(k+1)} exp(-(2ℓ + log(3x₀) + 2 log D + 1)/(d+1))` with `R = x₀/2` and
`D = (k+1)(d+1)`: the radius of W Prop. 4.1. -/
noncomputable def curveRW (k d x₀ : ℕ) (ℓ : ℝ) : ℝ :=
  ((x₀ : ℝ) / 2) ^ ((k : ℝ) / (k + 1)) *
    Real.exp (-(2 * ℓ + Real.log (3 * x₀) + 2 * Real.log (((k + 1) * (d + 1) : ℕ) : ℝ) + 1) /
      ((d : ℝ) + 1))

/-- `G = (∏_{a ≤ d} a!)^{k+1}`: `G` divides every interpolation determinant
`det [(m_i - x₀)^a n_i^b]` of integer points (`curveG_dvd_det`). -/
def curveG (k d : ℕ) : ℕ := (∏ a ∈ Finset.range (d + 1), a.factorial) ^ (k + 1)

/-- `ρ_G = G^{1/W}` with `W = D (D - 1) / 2`, `D = (k+1)(d+1)`. -/
noncomputable def curveRhoG (k d : ℕ) : ℝ :=
  (curveG k d : ℝ) ^
    ((1 : ℝ) / ((((k + 1) * (d + 1) : ℕ) : ℝ) * ((((k + 1) * (d + 1) : ℕ) : ℝ) - 1) / 2))

/-- `δ₃ = (2 · D! · D · k · R^{dD} (BF + 1)^{kD})⁻¹` of W Prop. 4.1. -/
noncomputable def curveδ3 (k d x₀ : ℕ) (ℓ : ℝ) : ℝ :=
  (2 * (((k + 1) * (d + 1)).factorial : ℝ) * (((k + 1) * (d + 1) : ℕ) : ℝ) * k *
    ((x₀ : ℝ) / 2) ^ (d * ((k + 1) * (d + 1))) *
    (curveBF x₀ ℓ + 1) ^ (k * ((k + 1) * (d + 1))))⁻¹

/-- The analytic clauses of W Proposition 3.1' at the window centre `x₀`, for a real `L` (in
`InterpolatingStatement`, `L = log t`) and an abstract point set `P` of pairs `(n, m)`.
With `Δ = D(x₀, x₀/2)`, `U = D(u₀, u₀/2)`, `u₀ = 1/x₀` and `ℓ = L / x₀`: `F` is holomorphic on
`Δ` and `κ` on `U`, and

* (a') `|F(m) - n| ≤ e^{-ℓ³}` for every `(n, m)` with `P (n, m)`, `2 m ≤ n`, `|m - x₀| ≤ x₀/2`;
* (b) `|F| ≤ 3 x₀ e^{2ℓ}` on `Δ`;
* (c) `F(1/u) = u⁻¹ ((1 - u)/2 + e^{L u + κ(u)}/e)` for `u ∈ U` with `1/u ∈ Δ`;
* (d) `|κ(u) - κ(u₀)| ≤ η₀ = 2 (log x₀ + 4)/x₀ + 2 e^{-ℓ/5}` on `U`, and `|κ(u₀)| ≤ 1`. -/
@[reducible] def WindowClauses (L : ℝ) (P : ℕ × ℕ → Prop) (x₀ : ℕ) (F κ : ℂ → ℂ) : Prop :=
  HoloOn F (closedBall (x₀ : ℂ) ((x₀ : ℝ) / 2)) ∧
  HoloOn κ (closedBall ((x₀ : ℂ)⁻¹) (((x₀ : ℝ))⁻¹ / 2)) ∧
  (∀ n m : ℕ, P (n, m) → 2 * m ≤ n → |(m : ℝ) - x₀| ≤ (x₀ : ℝ) / 2 →
    ‖F (m : ℂ) - (n : ℂ)‖ ≤ Real.exp (-(L / x₀) ^ 3)) ∧
  (∀ z ∈ closedBall (x₀ : ℂ) ((x₀ : ℝ) / 2), ‖F z‖ ≤ curveBF x₀ (L / x₀)) ∧
  (∀ u ∈ closedBall ((x₀ : ℂ)⁻¹) (((x₀ : ℝ))⁻¹ / 2),
    u⁻¹ ∈ closedBall (x₀ : ℂ) ((x₀ : ℝ) / 2) →
    F (u⁻¹) = u⁻¹ * ((1 - u) / 2 + Complex.exp ((L : ℂ) * u + κ u) / Complex.exp 1)) ∧
  (∀ u ∈ closedBall ((x₀ : ℂ)⁻¹) (((x₀ : ℝ))⁻¹ / 2),
    ‖κ u - κ ((x₀ : ℂ)⁻¹)‖ ≤ 2 * (Real.log x₀ + 4) / x₀ + 2 * Real.exp (-(L / x₀) / 5)) ∧
  ‖κ ((x₀ : ℂ)⁻¹)‖ ≤ 1

/-- **Proposition 3.1'** (W Proposition 3.1 with a long truncation).
For `t ≥ 2`, `x₀ ≥ e³⁰` and `ℓ = L / x₀ ≥ 100 log x₀` (`L = log t`) there are `F`, `κ`
satisfying `WindowClauses` at `x₀` for the point set `S(t)`: the pairs `(n, m)` with
`C(n, m) = t`. -/
def InterpolatingStatement : Prop :=
  ∀ t x₀ : ℕ, 2 ≤ t → Real.exp 30 ≤ x₀ → 100 * Real.log x₀ ≤ Real.log t / x₀ →
    ∃ F κ : ℂ → ℂ, WindowClauses (Real.log t) (fun p => p.1.choose p.2 = t) x₀ F κ

/-- **Proposition 4.1'** (W Proposition 4.1 with the radius gain `ρ_G`).
Let `k ≥ 1`, `d`, `x₀ ≥ 2` be natural numbers with `D = (k+1)(d+1) ≥ 12`, `ℓ ≥ 0`, `R = x₀/2`.
Let `F` be holomorphic on `D(x₀, R)` with `|F| ≤ BF = 3 x₀ e^{2ℓ}` there, `0 ≤ δ ≤ δ₃`, and `T` a
finite set of pairs of natural numbers `(n, m)` with `|m - x₀| ≤ r` and `|F(m) - n| ≤ δ`, where
`r ≤ min (R/2) (r_W ρ_G)`. Then there are polynomials `A₀, …, A_k` of degree `≤ d`, not all zero,
with `∑_b A_b(m) n^b = 0` for every `(n, m) ∈ T`. -/
def CurveStatement : Prop :=
  ∀ (k d x₀ : ℕ) (ℓ δ r : ℝ) (F : ℂ → ℂ) (T : Finset (ℕ × ℕ)),
    1 ≤ k → 2 ≤ x₀ → 12 ≤ (k + 1) * (d + 1) → 0 ≤ ℓ →
    HoloOn F (closedBall (x₀ : ℂ) ((x₀ : ℝ) / 2)) →
    (∀ z ∈ closedBall (x₀ : ℂ) ((x₀ : ℝ) / 2), ‖F z‖ ≤ curveBF x₀ ℓ) →
    0 ≤ δ → δ ≤ curveδ3 k d x₀ ℓ →
    r ≤ min ((x₀ : ℝ) / 4) (curveRW k d x₀ ℓ * curveRhoG k d) →
    (∀ p ∈ T, |(p.2 : ℝ) - x₀| ≤ r ∧ ‖F (p.2 : ℂ) - (p.1 : ℂ)‖ ≤ δ) →
    ∃ A : Fin (k + 1) → ℂ[X], (∀ b, (A b).natDegree ≤ d) ∧ (∃ b, A b ≠ 0) ∧
      ∀ p ∈ T, ∑ b : Fin (k + 1), (A b).eval (p.2 : ℂ) * (p.1 : ℂ) ^ (b : ℕ) = 0

/-- `a₀(k) = 10 (16k + 12)^{2k + 3/2} e^{10.75 k + 5.5}` (W Theorem 1.3). -/
noncomputable def a0 (k : ℕ) : ℝ :=
  10 * (16 * (k : ℝ) + 12) ^ ((2 : ℝ) * k + 3 / 2) * Real.exp (43 / 4 * k + 11 / 2)

/-- `T = L / (a₀ x₀)` of W Prop. 6.1. -/
noncomputable def zeroT (k : ℕ) (L x₀ : ℝ) : ℝ := L / (a0 k * x₀)

/-- `δ₅ = exp(-1000 (k+1)² (T+1) log(6x₀+6))` of W Prop. 6.1. -/
noncomputable def zeroδ5 (k : ℕ) (L x₀ : ℝ) : ℝ :=
  Real.exp (-1000 * ((k : ℝ) + 1) ^ 2 * (zeroT k L x₀ + 1) * Real.log (6 * x₀ + 6))

/-- **W Proposition 6.1** (zero estimate), verbatim: with `a₀ = a₀(k)`, `u₀ = 1/x₀`,
`Δ = D(x₀, x₀/2)`, `U = D(u₀, u₀/2)`, `T = L/(a₀ x₀)`; if `T ≥ 10 (k+1)²`, `d ≤ 2T`,
`k η ≤ 0.09`, `κ` holomorphic on `U` with `|κ(u) - κ(u₀)| ≤ η` and `|κ(u₀)| ≤ 1`,
`F(1/u) = u⁻¹ ((1-u)/2 + e^{L u + κ(u)}/e)` whenever `u ∈ U`, `1/u ∈ Δ`, `A_b` polynomials of
degree `≤ d` not all zero, `0 ≤ δ ≤ δ₅`, and `Z ⊆ D(x₀, x₀/(4a₀))` a finite set of points at
mutual distance `≥ 1` such that every `z ∈ Z` has a `w` with `∑ A_b(z) w^b = 0` and
`|F(z) - w| ≤ δ`, then `|Z| ≤ 17 (4k+3) T`. -/
def ZeroEstimateStatement : Prop :=
  ∀ (k d : ℕ) (L x₀ η δ : ℝ) (κ F : ℂ → ℂ) (A : Fin (k + 1) → ℂ[X]) (Z : Finset ℂ),
    1 ≤ k → 0 < L → 1 ≤ x₀ → 0 ≤ η →
    10 * ((k : ℝ) + 1) ^ 2 ≤ zeroT k L x₀ → (d : ℝ) ≤ 2 * zeroT k L x₀ → (k : ℝ) * η ≤ 9 / 100 →
    HoloOn κ (closedBall ((x₀ : ℂ)⁻¹) (x₀⁻¹ / 2)) →
    (∀ u ∈ closedBall ((x₀ : ℂ)⁻¹) (x₀⁻¹ / 2), ‖κ u - κ ((x₀ : ℂ)⁻¹)‖ ≤ η) →
    ‖κ ((x₀ : ℂ)⁻¹)‖ ≤ 1 →
    (∀ u ∈ closedBall ((x₀ : ℂ)⁻¹) (x₀⁻¹ / 2), u⁻¹ ∈ closedBall (x₀ : ℂ) (x₀ / 2) →
      F (u⁻¹) = u⁻¹ * ((1 - u) / 2 + Complex.exp ((L : ℂ) * u + κ u) / Complex.exp 1)) →
    (∀ b, (A b).natDegree ≤ d) → (∃ b, A b ≠ 0) → 0 ≤ δ → δ ≤ zeroδ5 k L x₀ →
    (∀ z ∈ Z, z ∈ closedBall (x₀ : ℂ) (x₀ / (4 * a0 k))) →
    (∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → 1 ≤ ‖z - z'‖) →
    (∀ z ∈ Z, ∃ w : ℂ, ∑ b : Fin (k + 1), (A b).eval z * w ^ (b : ℕ) = 0 ∧ ‖F z - w‖ ≤ δ) →
    (Z.card : ℝ) ≤ 17 * (4 * k + 3) * zeroT k L x₀

end Singmaster.SqrtLog
