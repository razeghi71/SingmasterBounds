/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Statements

/-!
# Components of the zero estimate

The proof of `ZeroEstimateStatement` (W Proposition 6.1) is split into components, each fixed
here as a `def … : Prop`:

* `Lemma51Statement`: W Lemma 5.1 (growth of exponential polynomials), `ZeroEstimate.Lemma51`.
* `TaylorTruncStatement`, `ExpSubOneStatement`: the Taylor truncation (6.4),
  `ZeroEstimate.Taylor`.
* `AlgebraQStatement`: the polynomials `Q_j` of (6.1), `ZeroEstimate.Algebra`.
* `JensenCountStatement`, `LagrangeBoundStatement`: Jensen's formula and Lagrange interpolation,
  `ZeroEstimate.Jensen`.
* `NumParamStatement`, `NumCbStatement`, `NumFinalStatement`, `NumJensenStatement`,
  `NumA0Statement`: the numerical inequalities (6.5), (6.6) and the end of the proof,
  `ZeroEstimate.Numerics`.

The assembly is `ZeroEstimate.Assembly`; the final theorem is `zeroEstimate` in
`Singmaster.SqrtLog.ZeroEstimate`.
-/

namespace Singmaster.SqrtLog

open Metric Polynomial

/-- The exponential polynomial `G₀(s) = ∑_{j ≤ k} R_j(s) e^{j T s}` of W Lemma 5.1. -/
noncomputable def expPolyG (k : ℕ) (T : ℝ) (R : Fin (k + 1) → ℂ[X]) (s : ℂ) : ℂ :=
  ∑ j : Fin (k + 1), (R j).eval s * Complex.exp (((j : ℕ) : ℂ) * (T : ℂ) * s)

/-- `C_a = ν 3^ν e^{5ϱ}` with `ϱ = max (2kT) (2ν)` (W Lemma 5.1). -/
noncomputable def zeroCa (k ν : ℕ) (T : ℝ) : ℝ :=
  ν * 3 ^ ν * Real.exp (5 * max (2 * k * T) (2 * ν))

/-- `C_b = 2ν ((k+1) 2^{4k+2})^{ν_max} e^{(4k+2)T} max (1, (4ν/T)^ν)` (W Lemma 5.1). -/
noncomputable def zeroCb (k ν νmax : ℕ) (T : ℝ) : ℝ :=
  2 * ν * (((k : ℝ) + 1) * 2 ^ (4 * k + 2)) ^ νmax * Real.exp ((4 * k + 2) * T) *
    max 1 ((4 * (ν : ℝ) / T) ^ ν)

/-- **W Lemma 5.1.** Let `G₀ = ∑_{j ≤ k} R_j e^{jTs}` with `deg R_j < ν_j`, `ν = ∑ ν_j`, and
`|G₀| ≤ m₀` on `|s| ≤ 1/2`. Then `|G₀| ≤ C_a m₀` on `|s| ≤ 5` and
`|R_j e^{jTs}| ≤ C_b m₀` on `|s| ≤ 4`. -/
def Lemma51Statement : Prop :=
  ∀ (k : ℕ) (T : ℝ) (ν : Fin (k + 1) → ℕ) (R : Fin (k + 1) → ℂ[X]) (m₀ : ℝ),
    1 ≤ k → 0 < T → (∀ j, (R j).degree < ν j) →
    (∀ s : ℂ, ‖s‖ ≤ 1 / 2 → ‖expPolyG k T R s‖ ≤ m₀) →
    (∀ s : ℂ, ‖s‖ ≤ 5 → ‖expPolyG k T R s‖ ≤ zeroCa k (∑ j, ν j) T * m₀) ∧
    (∀ (j : Fin (k + 1)) (s : ℂ), ‖s‖ ≤ 4 →
      ‖(R j).eval s * Complex.exp (((j : ℕ) : ℂ) * (T : ℂ) * s)‖ ≤
        zeroCb k (∑ j, ν j) (Finset.univ.sup ν) T * m₀)

/-- **Taylor truncation** (W (6.4)): a function `g` holomorphic on `D(0, ρ)`, `ρ ≥ 10`, with
`g 0 = 1` and `|g - 1| ≤ 1/10` there is approximated on `D(0, 5)` by its Taylor polynomial of
degree `J`, with error `(1/5) (5/ρ)^{J+1}`. -/
def TaylorTruncStatement : Prop :=
  ∀ (g : ℂ → ℂ) (ρ : ℝ) (J : ℕ), 10 ≤ ρ → DifferentiableOn ℂ g (closedBall 0 ρ) → g 0 = 1 →
    (∀ s ∈ closedBall (0 : ℂ) ρ, ‖g s - 1‖ ≤ 1 / 10) →
    ∃ P : ℂ[X], P.natDegree ≤ J ∧
      ∀ s : ℂ, ‖s‖ ≤ 5 → ‖g s - P.eval s‖ ≤ (1 / 5) * (5 / ρ) ^ (J + 1)

/-- `|e^z - 1| ≤ 1/10` for `|z| ≤ 0.09`. -/
def ExpSubOneStatement : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 9 / 100 → ‖Complex.exp z - 1‖ ≤ 1 / 10

/-- The polynomials `Q_j` of W (6.1): `u^{d+k} ∑_b A_b(1/u) (u⁻¹ ((1-u)/2 + Y/e))^b =
∑_j Q_j(u) Y^j` for `u ≠ 0`, `deg Q_j ≤ d + k`, and some `Q_j ≠ 0` if some `A_b ≠ 0`. -/
def AlgebraQStatement : Prop :=
  ∀ (k d : ℕ) (A : Fin (k + 1) → ℂ[X]), (∀ b, (A b).natDegree ≤ d) → (∃ b, A b ≠ 0) →
    ∃ Q : Fin (k + 1) → ℂ[X], (∀ j, (Q j).natDegree ≤ d + k) ∧ (∃ j, Q j ≠ 0) ∧
      ∀ u Y : ℂ, u ≠ 0 →
        u ^ (d + k) * ∑ b : Fin (k + 1),
            (A b).eval u⁻¹ * (u⁻¹ * ((1 - u) / 2 + Y / Complex.exp 1)) ^ (b : ℕ) =
          ∑ j : Fin (k + 1), (Q j).eval u * Y ^ (j : ℕ)

/-- **Jensen counting**: if `f` is holomorphic on `D(c, r)`, `|f(c)| ≥ a > 0`, `|f| ≤ B` on the
circle `|z - c| = r` (`a ≤ B`), then `f` has at most `log (B/a) / log 2` zeros in `D(c, r/2)`. -/
def JensenCountStatement : Prop :=
  ∀ (f : ℂ → ℂ) (c : ℂ) (r a B : ℝ) (S : Finset ℂ), 0 < r → HoloOn f (closedBall c r) →
    0 < a → a ≤ B → a ≤ ‖f c‖ → (∀ z ∈ sphere c r, ‖f z‖ ≤ B) →
    (∀ z ∈ S, z ∈ closedBall c (r / 2) ∧ f z = 0) →
    (S.card : ℝ) * Real.log 2 ≤ Real.log (B / a)

/-- **Lagrange interpolation bound** (W p. 11): a polynomial interpolating `G` on a `5/x`-separated
subset `S` of `D(0, 1/3)`, bounded by `N γ x^N` on `D(0, 4)`, where `|G| ≤ γ` on `S`. -/
def LagrangeBoundStatement : Prop :=
  ∀ (G : ℂ → ℂ) (S : Finset ℂ) (γ x : ℝ), 1 ≤ x → 0 ≤ γ →
    (∀ s ∈ S, ‖s‖ ≤ 1 / 3) → (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 5 / x ≤ ‖s - s'‖) →
    (∀ s ∈ S, ‖G s‖ ≤ γ) →
    ∃ P : ℂ[X], (∀ s ∈ S, P.eval s = G s) ∧
      ∀ s : ℂ, ‖s‖ ≤ 4 → ‖P.eval s‖ ≤ S.card * γ * x ^ S.card

/-- `ν = ν₀ + k ν₁` with `ν₀ = d + k + 1`, `ν_j = d + k + J + 1` for `j ≥ 1`. -/
def zeroNu (k d J : ℕ) : ℕ := (d + k + 1) + k * (d + k + J + 1)

/-- `ν_max = d + k + J + 1` (for `k ≥ 1`). -/
def zeroNuMax (k d J : ℕ) : ℕ := d + k + J + 1

/-- `δ' = (1/5) (10/a₀)^{J+1}` of W (6.4). -/
noncomputable def zeroδ' (k J : ℕ) : ℝ := (1 / 5) * (10 / a0 k) ^ (J + 1)

/-- W Prop. 6.1, parameter bookkeeping: for `k ≥ 1`, `T ≥ 10 (k+1)²`, `d ≤ 2T`,
`2T ≤ J ≤ 2T + 1`: `2kT ≤ ν ≤ (4k+3) T`, `ν_max ≤ 5T`, `ν ≥ 80`. -/
def NumParamStatement : Prop :=
  ∀ (k d J : ℕ) (T : ℝ), 1 ≤ k → 10 * ((k : ℝ) + 1) ^ 2 ≤ T → (d : ℝ) ≤ 2 * T → 2 * T ≤ J →
    (J : ℝ) ≤ 2 * T + 1 →
    2 * k * T ≤ (zeroNu k d J : ℝ) ∧ (zeroNu k d J : ℝ) ≤ (4 * k + 3) * T ∧
    (zeroNuMax k d J : ℝ) ≤ 5 * T ∧ (80 : ℝ) ≤ (zeroNu k d J : ℝ)

/-- W (6.5), (6.6): `2 k C_b δ' ≤ e^{-T}`. -/
def NumCbStatement : Prop :=
  ∀ (k d J : ℕ) (T : ℝ), 1 ≤ k → 10 * ((k : ℝ) + 1) ^ 2 ≤ T → (d : ℝ) ≤ 2 * T → 2 * T ≤ J →
    (J : ℝ) ≤ 2 * T + 1 →
    2 * (k : ℝ) * zeroCb k (zeroNu k d J) (zeroNuMax k d J) T * zeroδ' k J ≤ Real.exp (-T)

/-- W p. 11: `4 N₁ γ x₀^{N₁} ≤ m₀` from `δ ≤ δ₅` (divided by `m₀`), and `2 e³ δ ≤ 1`.
Here `γ / (m₀ δ) = 2.2 (k+1) 3^k 2 e³ C_b`, `N₁ ≤ 17 (4k+3) T + 1`. -/
def NumFinalStatement : Prop :=
  ∀ (k d J N₁ : ℕ) (L x₀ δ : ℝ), 1 ≤ k → 0 < L → 1 ≤ x₀ →
    10 * ((k : ℝ) + 1) ^ 2 ≤ zeroT k L x₀ → (d : ℝ) ≤ 2 * zeroT k L x₀ →
    2 * zeroT k L x₀ ≤ J → (J : ℝ) ≤ 2 * zeroT k L x₀ + 1 →
    (N₁ : ℝ) ≤ 17 * (4 * k + 3) * zeroT k L x₀ + 1 → 0 ≤ δ → δ ≤ zeroδ5 k L x₀ →
    4 * (N₁ : ℝ) * ((11 / 5) * ((k : ℝ) + 1) * 3 ^ k * (2 * Real.exp 3) *
      zeroCb k (zeroNu k d J) (zeroNuMax k d J) (zeroT k L x₀) * δ) * x₀ ^ N₁ ≤ 1 ∧
    2 * Real.exp 3 * δ ≤ 1

/-- End of the Jensen argument: `log (4 C_a + 3) ≤ 17 ν log 2` when `ν ≥ 80`, `kT ≤ ν`. -/
def NumJensenStatement : Prop :=
  ∀ (k ν : ℕ) (T : ℝ), 80 ≤ ν → (k : ℝ) * T ≤ ν →
    Real.log (4 * zeroCa k ν T + 3) ≤ 17 * (ν : ℝ) * Real.log 2

/-- `a₀(k) ≥ 280` for `k ≥ 1`. -/
def NumA0Statement : Prop := ∀ k : ℕ, 1 ≤ k → (280 : ℝ) ≤ a0 k

end Singmaster.SqrtLog
