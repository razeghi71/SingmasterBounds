/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Interpolation.Iteration
import Singmaster.SqrtLog.Interpolation.Bernoulli

/-!
# Holomorphy of the iterates on `Ω`

`Ω = {Re z > x₀/3, ‖z‖ < 5x₀/2}` (W §3). If `lg` is holomorphic on `Re z > 0`, then `g`, the
coefficients `a_j`, the maps `z ↦ Φ_z(w(z))` and the iterates `v_k` are holomorphic on `Ω`.
-/

namespace Singmaster.SqrtLog

/-- `Ω = {Re z > x₀/3, ‖z‖ < 5x₀/2}`. -/
def interpOmega (x₀ : ℕ) : Set ℂ := {z | (x₀ : ℝ) / 3 < z.re ∧ ‖z‖ < 5 * (x₀ : ℝ) / 2}

theorem isOpen_interpOmega (x₀ : ℕ) : IsOpen (interpOmega x₀) := by
  have h1 : IsOpen {z : ℂ | (x₀ : ℝ) / 3 < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {z : ℂ | ‖z‖ < 5 * (x₀ : ℝ) / 2} :=
    isOpen_lt continuous_norm continuous_const
  exact h1.inter h2

theorem interpOmega_re_pos {x₀ : ℕ} {z : ℂ} (hz : z ∈ interpOmega x₀) : 0 < z.re :=
  lt_of_le_of_lt (by positivity) hz.1

theorem interpOmega_ne_zero {x₀ : ℕ} {z : ℂ} (hz : z ∈ interpOmega x₀) : z ≠ 0 := by
  intro h
  have := interpOmega_re_pos hz
  simp [h] at this

theorem differentiableOn_interpG {L : ℝ} {lg : ℂ → ℂ} {x₀ : ℕ}
    (hd : DifferentiableOn ℂ lg {z : ℂ | 0 < z.re}) :
    DifferentiableOn ℂ (interpG L lg) (interpOmega x₀) := by
  unfold interpG
  refine DifferentiableOn.div (DifferentiableOn.const_add _ (hd.mono fun z hz =>
    interpOmega_re_pos hz)) differentiableOn_id fun z hz => interpOmega_ne_zero hz

theorem differentiableOn_interpA {L : ℝ} {lg : ℂ → ℂ} {x₀ : ℕ}
    (hd : DifferentiableOn ℂ lg {z : ℂ | 0 < z.re}) {j : ℕ} (hj : 1 ≤ j) :
    DifferentiableOn ℂ (interpA L lg j) (interpOmega x₀) := by
  have hj0 : (2 * (j : ℂ)) ≠ 0 := by
    have : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simpa using this
  have h1 : DifferentiableOn ℂ (powPoly j) (interpOmega x₀) :=
    (differentiable_powPoly j).differentiableOn
  have h2 : DifferentiableOn ℂ (fun z => Complex.exp (-(2 * (j : ℂ)) * interpG L lg z))
      (interpOmega x₀) :=
    ((differentiableOn_interpG (L := L) hd).const_mul (-(2 * (j : ℂ)))).cexp
  have h3 : DifferentiableOn ℂ (fun z : ℂ => 2 * (j : ℂ) * z) (interpOmega x₀) :=
    differentiableOn_id.const_mul _
  have h4 := (h1.mul h2).div h3 fun z hz => mul_ne_zero hj0 (interpOmega_ne_zero hz)
  exact h4

theorem differentiableOn_interpPhi {L : ℝ} {lg : ℂ → ℂ} {x₀ : ℕ}
    (hd : DifferentiableOn ℂ lg {z : ℂ | 0 < z.re}) (N : ℕ) {w : ℂ → ℂ}
    (hw : DifferentiableOn ℂ w (interpOmega x₀)) :
    DifferentiableOn ℂ (fun z => interpPhi L lg N z (w z)) (interpOmega x₀) := by
  unfold interpPhi
  refine DifferentiableOn.fun_sum fun j hj => ?_
  exact (differentiableOn_interpA hd (Finset.mem_Icc.1 hj).1).mul
    ((hw.const_mul _).cexp)

theorem differentiableOn_interpIter {L : ℝ} {lg : ℂ → ℂ} {x₀ : ℕ}
    (hd : DifferentiableOn ℂ lg {z : ℂ | 0 < z.re}) (N k : ℕ) :
    DifferentiableOn ℂ (interpIter L lg N k) (interpOmega x₀) := by
  induction k with
  | zero => exact differentiableOn_const _
  | succ k ih => exact differentiableOn_interpPhi hd N ih

end Singmaster.SqrtLog
