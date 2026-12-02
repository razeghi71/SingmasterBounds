# SingmasterBounds: Lean 4 formalization of bounds for Singmaster's conjecture

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24758073.svg)](https://doi.org/10.5281/zenodo.24758073)

Let `N(t)` be the number of pairs `(n, k)` with `C(n, k) = t`. Singmaster's conjecture (1971)
asserts that `N(t)` is bounded for `t ≥ 2`. This repository contains a complete Lean 4 / Mathlib
formalization of two results on it: the main statement of Theorem 1.3 of Matomäki, Radziwiłł,
Shao, Tao and Teräväinen (MRSTT), which says that a large `t` has at most two representations
`t = C(n, m)` with `exp((log n)^(2/3+ε)) ≤ m ≤ n/2`, and the unconditional bound
`N(t) ≤ C √(log t)`. The second result is B. Whitmore's bound `N(t) ≤ (log t)^(1/2+o(1))` with
the `o(1)` removed; Whitmore proved his bound in Lean assuming MRSTT, while here MRSTT is proved
as well. No `sorry`, no `axiom`, no `native_decide`; the only external mathematical input beyond
Mathlib is the prime number theorem with the classical error term from PrimeNumberTheoremAnd.

## Main theorems

The entry point is [`Singmaster/Main.lean`](Singmaster/Main.lean). The definitions are in
[`Singmaster/Defs.lean`](Singmaster/Defs.lean):

```lean
namespace Singmaster

/-- All positions `(n, k)` of Pascal's triangle holding the value `t`. -/
def reps (t : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (t + 1)) ×ˢ (Finset.range (t + 1))).filter fun p => Nat.choose p.1 p.2 = t

/-- Number of occurrences of `t` in Pascal's triangle. -/
def N (t : ℕ) : ℕ := (reps t).card

/-- The main statement of MRSTT Theorem 1.3. -/
def MRSTT : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ t₁ : ℕ, ∀ t : ℕ, t₁ ≤ t →
    {p : ℕ × ℕ | p.1.choose p.2 = t ∧ Real.exp (Real.log p.1 ^ ((2 : ℝ) / 3 + ε)) ≤ p.2 ∧
      2 * p.2 ≤ p.1}.ncard ≤ 2

theorem mrstt : MRSTT

theorem N_le_sqrt_log : ∃ C : ℝ, ∀ t : ℕ, 2 ≤ t → (N t : ℝ) ≤ C * Real.sqrt (Real.log t)

end Singmaster
```

Remarks on the formulation.

* For `t ≥ 2` every position with `C(n, k) = t` has `k ≤ n ≤ t`, so `reps t` contains all of
  them (`Singmaster.mem_reps`) and `N t` is the true count.
* For `t ≥ 2` the set in `MRSTT` is a subset of `reps t`, hence finite, so `Set.ncard` is its
  number of elements. The definition is identical, up to the `Real.` prefix, to the hypothesis
  `Singmaster.MRSTT` of Whitmore's Lean repository
  ([benwh1/singmaster-bound](https://github.com/benwh1/singmaster-bound)).
* The constant `C` is not computed. All thresholds in the proof are existential. The underlying
  argument is effective in principle, but the constant is astronomically large: the window lemma
  needs `log log t ≥ (180 a₀(2))^(5/2) ≈ 10^60`, and the threshold `t₁(1/30)` of MRSTT is not
  computed.

## What is proved and what is imported

Everything is proved in this repository from Mathlib, except for one theorem of
[PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd):

```lean
theorem StrongPNT : ∃ c > 0,
    (ψ - id) =O[atTop] fun (x : ℝ) ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2))
```

(`PrimeNumberTheoremAnd/StrongPNT.lean`, with `ψ = ChebyshevPsi = Chebyshev.psi`). It is used
only in [`Singmaster/MRSTT/PNT.lean`](Singmaster/MRSTT/PNT.lean), where it is turned into the
error term `|ψ(x) - x| ≤ C x / (log x)^A` that MRSTT use. Both dependencies are pinned in
`lake-manifest.json`: Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag `v4.36.0`),
PrimeNumberTheoremAnd at `471f10c8164d59ed782680c5cd5d884e632e43c9`; the toolchain is
`leanprover/lean4:v4.36.0`.

In particular the following are formalized here and not taken from elsewhere: Vaughan's identity,
the van der Corput estimates, Vinogradov's mean value theorem and exponential sum estimate
(Iwaniec–Kowalski, Theorem 8.25), the digamma asymptotics, and all of Whitmore's analytic
propositions.

## Proof structure

### MRSTT Theorem 1.3 (main statement)

`Singmaster.mrstt` is the chain of the paper. Lemma, proposition and equation numbers follow
arXiv:2106.03335v1:

```
Lemma 4.1 (Vinogradov) → Prop. 4.2 → Prop. 1.12 → Prop. 1.9 → (Prop. 1.10) → Theorem 1.3
```

```lean
theorem mrstt : MRSTT :=
  mrstt_of_distanceBound <| distance_bound <| primeEquidistribution_of_expSum <|
    norm_sum_eC_inv_pow_le vinogradovEstimate
```

| File or directory (`Singmaster/MRSTT/`) | Content | Paper |
|---|---|---|
| `Statements.lean` | the interface statements `VinogradovEstimate`, `ExpSumIntegersEstimate`, `PrimeEquidistribution`, `DistanceBound` | Lemma 4.1, Prop. 4.2, (3.7), Prop. 1.9 |
| `Legendre.lean` | `v_p(C(n, k))` through fractional parts | (1.12)–(1.13) |
| `FewIntegerValues.lean` | few integer values of a function with small `k`-th derivative | Lemma 2.2 |
| `Digamma.lean`, `BinomReal.lean` | `ψ`, `ψ'`, `ψ''`, Stirling; the real binomial and `f_t` | (2.1)–(2.11), Prop. 2.1 |
| `Interior.lean` | three close solutions are impossible; deduction of Theorem 1.3 | Cor. 2.3, Prop. 1.10, §1.2 |
| `Scale.lean` | choice of the scale `P` | Lemma 3.1 |
| `Sawtooth.lean` | truncated Fourier series of `1/2 - {x}` | (3.5), IK (4.18) |
| `OscillatoryIntegral.lean` | first derivative test for `∫ e(A/t + B/t^(k+1)) dt` | IK Lemma 8.9 |
| `Distance/`, `Distance.lean` | covariance estimates and the distance bound | Prop. 3.2, §3, Prop. 1.9 |
| `VanDerCorput.lean` | `k`-th derivative tests, `k = 2, …, 5` | used in Prop. 4.2, IK Thm 8.4 |
| `Vinogradov/`, `Vinogradov.lean` | Vinogradov's mean value theorem and estimate | Lemma 4.1 = IK Thm 8.25 |
| `ExpSumIntegers.lean` | exponential sums over integers | Prop. 4.2 |
| `Vaughan.lean`, `PNT.lean` | Vaughan's identity; PNT with error `x / log^A x` | IK Prop. 13.4 |
| `PrimeSums/`, `PrimeSums.lean` | Type I/II sums, equidistribution of `N/p + M/p^j` | Prop. 1.12, (3.7) |

### `N(t) ≤ C √(log t)`

```lean
theorem N_le_sqrt_log : ∃ C : ℝ, ∀ t : ℕ, 2 ≤ t → (N t : ℝ) ≤ C * Real.sqrt (Real.log t) :=
  SqrtLog.N_le_sqrt_log_of mrstt (SqrtLog.interpolating_of_stirling SqrtLog.stirling)
    SqrtLog.curve SqrtLog.zeroEstimate
```

The argument is Whitmore's (preprint hexagon:2611.00106, "W"; numbering as there) with `k = 2`
and the following changes.

* **Proposition 3.1'.** The series defining the interpolating function `F` is truncated after
  `N = ⌊x₀/8⌋ + ⌈ℓ²⌉` terms instead of `⌊x₀/8⌋`, which gives `|F(m) - n| ≤ e^(-ℓ³)` at the
  integer points instead of `e^(-L/8)`. This needs bounds for Bernoulli polynomials in every
  degree (`SqrtLog/Interpolation/Bernoulli.lean`).
* **Proposition 4.1'.** Every interpolation determinant `det[(m_i - x₀)^a n_i^b]` of integer
  points is divisible by `G = (∏_{a ≤ d} a!)^(k+1)` (`SqrtLog/Curve/Divisibility.lean`), so it
  vanishes once it is smaller than `G`. This enlarges the admissible radius by
  `ρ_G = G^(1/W)`, `W = D(D-1)/2`. The Schwarz lemma for interpolation determinants is proved
  directly (`SqrtLog/Curve/Schwarz.lean`).
* **Lemma 7.2'.** The window lemma holds with radius `r_M = min(M/(4a₀), c₂ (ML)^(1/3))` for all
  `M ∈ [√L, L/(log L)^(7/5)]`. With the precision `e^(-ℓ³)`, W's condition (7.2), which fails near
  `M = √L`, is not needed (`SqrtLog/Precision.lean`). The block bound `3L/r_M` is then geometric in
  `M` and equals `O(√L)` at `M = √L`, which removes the `o(1)` from the exponent.

W Lemma 2.1, Lemma 5.1, Proposition 6.1 (the zero estimate) and Lemma 7.1 are used unchanged and
are proved here.

| File or directory (`Singmaster/SqrtLog/`) | Content | W |
|---|---|---|
| `Statements.lean` | `StirlingStatement`, `InterpolatingStatement`, `CurveStatement`, `ZeroEstimateStatement` | Lemma 2.1, Props. 3.1', 4.1', 6.1 |
| `Stirling/`, `Stirling.lean` | holomorphic `log Γ(z+1)` with the Binet bound | Lemma 2.1, §9 |
| `Interpolation/`, `Interpolation.lean` | the interpolating function `F` | Prop. 3.1' |
| `Curve/`, `Curve.lean` | an algebraic curve through the points of a window | Prop. 4.1' |
| `ZeroEstimate/`, `ZeroEstimate.lean` | growth of exponential polynomials; the zero estimate | Lemma 5.1, Prop. 6.1 |
| `Parameters.lean`, `ParameterFacts.lean`, `RadiusGain.lean`, `Radius.lean`, `Precision.lean` | the parameters of the window lemma | §6, §7 |
| `WindowLemma.lean` | at most `L/M` points in a window | Lemma 7.2' |
| `WindowCover.lean`, `DyadicSum.lean` | windows → dyadic blocks → `√L < m < M₁` | (7.3), §7 |
| `LargeColumns.lean` | at most two points with `m ≥ M₁`, from `MRSTT` | Lemma 7.1 |
| `Assembly.lean` | `N(t) ≤ C √(log t)` from the components | proof of Thm 1.3 |

[`Singmaster/LeftHalf.lean`](Singmaster/LeftHalf.lean) contains the elementary facts used by
both parts: `N t ≤ 2 |{(n, k) : C(n, k) = t, 2k ≤ n}|` and Singmaster's bound
`N t ≤ 2 log₂ t`, which covers the finitely many `t` below the thresholds.

## Building

Install [elan](https://github.com/leanprover/elan); it reads the toolchain from
`lean-toolchain`. Then

```bash
lake exe cache get   # downloads the compiled Mathlib
lake build
```

`lake exe cache get` clones the dependencies and unpacks the compiled Mathlib; it does not cover
PrimeNumberTheoremAnd, so the 14 of its files that `StrongPNT` depends on are compiled by
`lake build`, together with the 98 files of this repository. Measured on a fresh clone on an
Apple M1 Max (10 cores, 32 GB), with the compressed Mathlib files already in `~/.cache/mathlib`:
82 s for `lake exe cache get` and 263 s for `lake build`. Without that local cache, the download
of the compressed Mathlib files comes on top.

Lake prints a warning for every file that imports `Mathlib` without using the module system;
it does not affect the result.

## Checking the axioms

```bash
lake env lean scripts/check_axioms.lean
```

prints

```
'Singmaster.mrstt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Singmaster.N_le_sqrt_log' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three standard axioms of Lean and Mathlib. The continuous integration workflow
(`.github/workflows/build.yml`) builds the project, compares this output, and checks that no
source file contains `sorry`, `admit`, `axiom` or `native_decide`.

## Credits and provenance

* K. Matomäki, M. Radziwiłł, X. Shao, T. Tao, J. Teräväinen, *Singmaster's conjecture in the
  interior of Pascal's triangle*, Q. J. Math. 73 (2022) 1137–1177, doi:10.1093/qmath/haac006,
  arXiv:2106.03335. The formalization of the main statement of Theorem 1.3 follows this paper
  (numbering of arXiv v1), and Iwaniec–Kowalski, *Analytic Number Theory*, for Vinogradov's
  estimate, Vaughan's identity and the van der Corput estimates.
* B. Whitmore, *An improved upper bound on the number of representations of an integer as a
  binomial coefficient*, preprint hexagon:2611.00106 (2026), and its Lean repository
  [benwh1/singmaster-bound](https://github.com/benwh1/singmaster-bound), which proves
  `N(t) ≤ (log t)^(1/2+o(1))` in Lean with MRSTT as a hypothesis. The present proof follows
  Whitmore's paper and differs in two respects: the Lean proof does not assume MRSTT, which is
  proved here, and the exponent is exactly `1/2`, through the three changes listed above. The
  price is an astronomically large constant.
* Whitmore's repository has no license, and no code from it is included here. The file
  `Singmaster/SqrtLog/Curve/Schwarz.lean` was rewritten from the mathematical statement after an
  earlier version was found to follow that repository too closely; a line-by-line comparison
  with that repository finds no common run of more than four non-trivial lines. The definition
  `MRSTT` is intentionally the same as Whitmore's hypothesis of the same name (up to the `Real.`
  prefix), so that the two developments can be compared.
* The prime number theorem with error term is `StrongPNT` of the PrimeNumberTheoremAnd project.

## Use of AI

The formalization was produced with heavy assistance from AI coding agents, directed and
reviewed by the author. This includes the Lean code and the details of the changes to
Whitmore's argument. The correctness of the results does not rest on this process: every proof
is checked by the Lean kernel, and the statements of the main theorems and definitions are short
enough to be checked by a reader against the papers (`Singmaster/Defs.lean`,
`Singmaster/Main.lean`).

## Citation

See [`CITATION.cff`](CITATION.cff). Please also cite the MRSTT paper and Whitmore's preprint.

## License

Apache License 2.0, see [`LICENSE`](LICENSE).
