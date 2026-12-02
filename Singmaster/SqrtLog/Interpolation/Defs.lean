/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Statements

/-!
# Definitions for the interpolating function

Notation of W Proposition 3.1: `L = log t`, `lg` is a holomorphic `log Γ(z+1)`
(`StirlingStatement`), `g(z) = (L + lg z)/z`,
`P_{2j}(z) = (B_{2j+1}((z+1)/2) - B_{2j+1}((1-z)/2))/(2j+1)` (so that
`P_{2j}(m) = ∑_{i<m} (i - (m-1)/2)^{2j}`), `a_j(z) = P_{2j}(z) e^{-2j g(z)}/(2jz)`,
`Φ_z(w) = ∑_{j=1}^N a_j(z) e^{-2jw}`, and `interpIter` is the `k`-th iterate `Φ_z ∘ ⋯ ∘ Φ_z (0)`.
-/

namespace Singmaster.SqrtLog

/-- The Bernoulli polynomial `B_p` evaluated at a complex number. -/
noncomputable def bernC (p : ℕ) (y : ℂ) : ℂ := (Polynomial.bernoulli p).aeval y

/-- `P_{2j}(z) = (B_{2j+1}((z+1)/2) - B_{2j+1}((1-z)/2))/(2j+1)`. -/
noncomputable def powPoly (j : ℕ) (z : ℂ) : ℂ :=
  (bernC (2 * j + 1) ((z + 1) / 2) - bernC (2 * j + 1) ((1 - z) / 2)) / ((2 * j + 1 : ℕ) : ℂ)

/-- `g(z) = (L + lg z)/z`. -/
noncomputable def interpG (L : ℝ) (lg : ℂ → ℂ) (z : ℂ) : ℂ := ((L : ℂ) + lg z) / z

/-- `a_j(z) = P_{2j}(z) e^{-2j g(z)}/(2jz)`. -/
noncomputable def interpA (L : ℝ) (lg : ℂ → ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  powPoly j z * Complex.exp (-(2 * (j : ℂ)) * interpG L lg z) / (2 * (j : ℂ) * z)

/-- `Φ_z(w) = ∑_{j=1}^N a_j(z) e^{-2jw}`. -/
noncomputable def interpPhi (L : ℝ) (lg : ℂ → ℂ) (N : ℕ) (z w : ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 N, interpA L lg j z * Complex.exp (-(2 * (j : ℂ)) * w)

/-- The iterates `v₀ = 0`, `v_{i+1}(z) = Φ_z(v_i(z))`. -/
noncomputable def interpIter (L : ℝ) (lg : ℂ → ℂ) (N : ℕ) : ℕ → ℂ → ℂ
  | 0 => fun _ => 0
  | k + 1 => fun z => interpPhi L lg N z (interpIter L lg N k z)

/-- `c = n - (m-1)/2`. -/
noncomputable def interpC (n m : ℕ) : ℝ := (n : ℝ) - ((m : ℝ) - 1) / 2

/-- The power sum `∑_{i<m} (i - (m-1)/2)^{2j}`. -/
noncomputable def interpPS (j m : ℕ) : ℝ :=
  ∑ i ∈ Finset.range m, ((i : ℝ) - ((m : ℝ) - 1) / 2) ^ (2 * j)

/-- `P_{2j}(m)/(2 j m c^{2j})`, the `j`-th term of the series for `v*`. -/
noncomputable def interpTerm (n m j : ℕ) : ℝ :=
  interpPS j m / (2 * j * m * interpC n m ^ (2 * j))

end Singmaster.SqrtLog
