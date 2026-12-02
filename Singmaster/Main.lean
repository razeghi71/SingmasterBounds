/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.MRSTT.Vinogradov
import Singmaster.MRSTT.ExpSumIntegers
import Singmaster.MRSTT.PrimeSums
import Singmaster.MRSTT.Distance
import Singmaster.MRSTT.Interior
import Singmaster.SqrtLog.Assembly
import Singmaster.SqrtLog.Stirling
import Singmaster.SqrtLog.Interpolation
import Singmaster.SqrtLog.Curve
import Singmaster.SqrtLog.ZeroEstimate

/-!
# Main theorems

`N t` is the number of pairs `(n, k)` with `Nat.choose n k = t` (`Singmaster.Defs`).

* `mrstt`: the main statement of **Theorem 1.3** of Matomäki, Radziwiłł, Shao, Tao, Teräväinen,
  *Singmaster's conjecture in the interior of Pascal's triangle*, Q. J. Math. 73 (2022) 1137–1177
  (arXiv:2106.03335): for `0 < ε < 1` and `t` large, at most two solutions of `C(n, m) = t` satisfy
  `exp ((log n) ^ (2/3 + ε)) ≤ m ≤ n / 2`. The proof is the chain of the paper:
  Lemma 4.1 (Vinogradov) → Proposition 4.2 (exponential sums over integers) → Proposition 1.12
  (equidistribution over primes) → Proposition 1.9 (distance bound) → Theorem 1.3, the last step
  through Proposition 1.10.
* `N_le_sqrt_log`: `N t ≤ C √(log t)` for all `t ≥ 2`, with an absolute constant `C`. This is
  B. Whitmore's bound `N t ≤ (log t) ^ (1/2 + o(1))` (hexagon:2611.00106) with the `o(1)` removed,
  and with `MRSTT` proved instead of assumed. Whitmore's argument is followed with `k = 2`, a
  modified interpolation (Proposition 3.1'), a modified curve proposition (Proposition 4.1') and
  the resulting window lemma (Lemma 7.2'); see `Singmaster.SqrtLog.Statements`.
-/

namespace Singmaster

/-- **Matomäki–Radziwiłł–Shao–Tao–Teräväinen, Theorem 1.3** (main statement). For every
`0 < ε < 1` there is `t₁` such that for `t ≥ t₁` at most two pairs `(n, m)` satisfy
`C(n, m) = t` and `exp ((log n) ^ (2/3 + ε)) ≤ m ≤ n / 2`. -/
theorem mrstt : MRSTT :=
  mrstt_of_distanceBound <| distance_bound <| primeEquidistribution_of_expSum <|
    norm_sum_eC_inv_pow_le vinogradovEstimate

/-- **`N t ≪ √(log t)`.** There is an absolute constant `C` such that every `t ≥ 2` occurs at
most `C √(log t)` times in Pascal's triangle. -/
theorem N_le_sqrt_log : ∃ C : ℝ, ∀ t : ℕ, 2 ≤ t → (N t : ℝ) ≤ C * Real.sqrt (Real.log t) :=
  SqrtLog.N_le_sqrt_log_of mrstt (SqrtLog.interpolating_of_stirling SqrtLog.stirling)
    SqrtLog.curve SqrtLog.zeroEstimate

end Singmaster
