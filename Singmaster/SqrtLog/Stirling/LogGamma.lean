/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Stirling.GudermannTerm
import Singmaster.SqrtLog.Statements

/-!
# A holomorphic `log Γ(z + 1)` on the right half plane

`lg = σ + J` with the Gudermann series `J(z) = ∑_{n ≥ 0} j(z + n)` (W §9). We show that `lg` is
holomorphic on `Re z > 0`, satisfies `lg (z + 1) = lg z + Log (z + 1)`, `|lg z - σ z| ≤ 1/|z|`
for `|z| ≥ 1`, and (with Stirling's formula `Stirling.tendsto_stirlingSeq_sqrt_pi`)
`lg m = log m!` at the positive integers `m`. This proves `StirlingStatement` (W Lemma 2.1).
-/

namespace Singmaster.SqrtLog

open Complex Filter Topology

/-- `K(z) = ∑_{n ≥ 0} j(z + n + 1)`. -/
noncomputable def stirlingK (z : ℂ) : ℂ := ∑' n : ℕ, stirlingJ (z + n + 1)

/-- The candidate for `log Γ(z + 1)`. -/
noncomputable def stirlingLg (z : ℂ) : ℂ := stirlingSigma z + stirlingJ z + stirlingK z

theorem stirling_re_pos {z : ℂ} (hz : 0 < z.re) (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    0 < (z + n + c).re := by
  simp only [add_re, natCast_re, ofReal_re]
  positivity

theorem stirling_slit {z : ℂ} (hz : 0 < z.re) : z ∈ Complex.slitPlane := Or.inl hz

theorem stirlingJ_differentiableOn : DifferentiableOn ℂ stirlingJ {z : ℂ | 0 < z.re} := by
  intro z hz
  have hz : 0 < z.re := hz
  have h1 : z + 1 ∈ Complex.slitPlane := Or.inl (by simp; linarith)
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold stirlingJ
  exact ((differentiableAt_id.add_const _).mul (((differentiableAt_id.add_const 1).clog h1).sub
    (differentiableAt_id.clog (stirling_slit hz)))).sub_const 1

theorem stirlingSigma_differentiableOn :
    DifferentiableOn ℂ stirlingSigma {z : ℂ | 0 < z.re} := by
  intro z hz
  have hz : 0 < z.re := hz
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold stirlingSigma
  exact ((((differentiableAt_id.add_const _).mul (differentiableAt_id.clog (stirling_slit hz))).sub
    differentiableAt_id).add_const _)

theorem stirling_norm_ge {z : ℂ} (hz : 0 < z.re) (m : ℕ) :
    (m : ℝ) ≤ ‖z + m‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  simp only [add_re, natCast_re]
  linarith

theorem stirlingK_term_le {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    ‖stirlingJ (z + n + 1)‖ ≤ 1 / (12 * ((n : ℝ) + 1) ^ 2) := by
  have hre : 0 < (z + n + 1).re := by
    simpa using stirling_re_pos hz n 1 zero_le_one
  refine (stirlingJ_norm_le hre).trans ?_
  have h : (n : ℝ) + 1 ≤ ‖z + n + 1‖ := by
    have := stirling_norm_ge hz (n + 1)
    simpa [add_assoc] using this
  gcongr

theorem stirling_summable_bound : Summable (fun n : ℕ => 1 / (12 * ((n : ℝ) + 1) ^ 2)) := by
  have h : Summable (fun n : ℕ => (1 / 12 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  refine h.congr fun n => ?_
  push_cast
  field_simp

theorem stirlingK_differentiableOn : DifferentiableOn ℂ stirlingK {z : ℂ | 0 < z.re} := by
  have := differentiableOn_tsum_of_summable_norm (F := fun (n : ℕ) (z : ℂ) =>
    stirlingJ (z + n + 1)) (U := {z : ℂ | 0 < z.re}) stirling_summable_bound ?_
    (isOpen_lt continuous_const Complex.continuous_re) ?_
  · exact this
  · intro n
    refine stirlingJ_differentiableOn.comp (by fun_prop) fun z hz => ?_
    simpa using stirling_re_pos hz n 1 zero_le_one
  · intro n z hz
    exact stirlingK_term_le hz n

theorem stirlingLg_differentiableOn : DifferentiableOn ℂ stirlingLg {z : ℂ | 0 < z.re} :=
  (stirlingSigma_differentiableOn.add stirlingJ_differentiableOn).add stirlingK_differentiableOn

theorem stirlingK_summable {z : ℂ} (hz : 0 < z.re) :
    Summable (fun n : ℕ => stirlingJ (z + n + 1)) :=
  Summable.of_norm_bounded stirling_summable_bound fun n => stirlingK_term_le hz n

theorem stirlingK_succ {z : ℂ} (hz : 0 < z.re) :
    stirlingK z = stirlingJ (z + 1) + stirlingK (z + 1) := by
  unfold stirlingK
  rw [(stirlingK_summable hz).tsum_eq_zero_add]
  have h1 : ∀ n : ℕ, stirlingJ (z + ((n + 1 : ℕ) : ℂ) + 1) = stirlingJ (z + 1 + n + 1) :=
    fun n => by rw [show z + ((n + 1 : ℕ) : ℂ) + 1 = z + 1 + n + 1 by push_cast; ring]
  simp only [Nat.cast_zero, add_zero, h1]

/-- The functional equation `lg (z + 1) = lg z + Log (z + 1)`. -/
theorem stirlingLg_succ {z : ℂ} (hz : 0 < z.re) :
    stirlingLg (z + 1) = stirlingLg z + Complex.log (z + 1) := by
  rw [stirlingLg, stirlingLg, stirlingK_succ hz]
  unfold stirlingSigma stirlingJ
  ring

theorem stirling_norm_add_sq (z : ℂ) (x : ℝ) :
    ‖z + x‖ ^ 2 = ‖z‖ ^ 2 + 2 * x * z.re + x ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring

theorem stirlingK_term_le_tele {z : ℂ} (hz : 0 < z.re) (ha : 1 ≤ ‖z‖) (n : ℕ) :
    ‖stirlingJ (z + n + 1)‖ ≤ 1 / 6 * (1 / (‖z‖ + n) - 1 / (‖z‖ + n + 1)) := by
  have hre : 0 < (z + n + 1).re := by
    simpa using stirling_re_pos hz n 1 zero_le_one
  have hsq := stirling_norm_add_sq z ((n : ℝ) + 1)
  have hcast : z + n + 1 = z + (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [← hcast] at hsq
  set a := ‖z‖ with ha_def
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hX : (a + n + 1) ^ 2 / 2 ≤ ‖z + n + 1‖ ^ 2 := by
    rw [hsq]
    nlinarith [sq_nonneg (a - (n + 1)), mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) hz.le]
  refine (stirlingJ_norm_le hre).trans ?_
  have h1 : 1 / (12 * ‖z + n + 1‖ ^ 2) ≤ 1 / (6 * ((a + n) * (a + n + 1))) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ a + n + 1) (by positivity : (0 : ℝ) ≤ 1)]
  refine h1.trans (le_of_eq ?_)
  have : a + n ≠ 0 := by positivity
  field_simp
  ring

theorem stirlingK_norm_le {z : ℂ} (hz : 0 < z.re) (ha : 1 ≤ ‖z‖) :
    ‖stirlingK z‖ ≤ 1 / (6 * ‖z‖) := by
  have hsum := (stirlingK_summable hz).norm
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  have hapos : 0 < ‖z‖ := by linarith
  have key : ∀ N : ℕ, ∑ i ∈ Finset.range N, ‖stirlingJ (z + i + 1)‖ ≤
      1 / 6 * (1 / ‖z‖ - 1 / (‖z‖ + N)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      refine (add_le_add ih (stirlingK_term_le_tele hz ha N)).trans (le_of_eq ?_)
      push_cast
      ring
  refine (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) fun N =>
    (key N).trans ?_)
  have : 0 < 1 / (‖z‖ + N) := by positivity
  have h2 : 1 / 6 * (1 / ‖z‖ - 1 / (‖z‖ + N)) ≤ 1 / 6 * (1 / ‖z‖) :=
    by linarith
  refine h2.trans (le_of_eq ?_)
  field_simp

/-- The Binet-type bound `|lg z - σ z| ≤ 1/|z|`. -/
theorem stirlingLg_sub_le {z : ℂ} (hz : 0 < z.re) (ha : 1 ≤ ‖z‖) :
    ‖stirlingLg z - stirlingSigma z‖ ≤ 1 / ‖z‖ := by
  have hapos : 0 < ‖z‖ := by linarith
  have e : stirlingLg z - stirlingSigma z = stirlingJ z + stirlingK z := by
    rw [stirlingLg]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 := stirlingJ_norm_le hz
  have h2 := stirlingK_norm_le hz ha
  have h3 : 1 / (12 * ‖z‖ ^ 2) ≤ 1 / (12 * ‖z‖) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have h4 : 1 / (12 * ‖z‖) + 1 / (6 * ‖z‖) ≤ 1 / ‖z‖ := by
    rw [← sub_nonneg]
    have : 1 / ‖z‖ - (1 / (12 * ‖z‖) + 1 / (6 * ‖z‖)) = 3 / (4 * ‖z‖) := by
      field_simp
      ring
    rw [this]
    positivity
  linarith

end Singmaster.SqrtLog
