/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.ZeroEstimate.Lemma51.Algebra

/-!
# Lemma 5.1: coefficientwise domination of polynomials

`Dom f g`: the real polynomial `g` dominates the complex polynomial `f` coefficientwise. The
relation is stable under products, powers and the shifts `divX`, and gives
`|f(w)| ≤ g(|w|)`. It is used to bound the shifted characteristic polynomials `χ_t` on circles.
-/

namespace Singmaster.SqrtLog.Lemma51

open Polynomial

/-- `g ∈ ℝ[X]` dominates `f ∈ ℂ[X]` coefficientwise. -/
def Dom (f : ℂ[X]) (g : ℝ[X]) : Prop := ∀ l, ‖f.coeff l‖ ≤ g.coeff l

lemma Dom.nonneg {f : ℂ[X]} {g : ℝ[X]} (h : Dom f g) (l : ℕ) : 0 ≤ g.coeff l :=
  (norm_nonneg _).trans (h l)

lemma Dom.mul {f f' : ℂ[X]} {g g' : ℝ[X]} (h : Dom f g) (h' : Dom f' g') :
    Dom (f * f') (g * g') := by
  intro n
  rw [coeff_mul, coeff_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
  rw [norm_mul]
  exact mul_le_mul (h _) (h' _) (norm_nonneg _) ((h.nonneg _))

lemma Dom.pow {f : ℂ[X]} {g : ℝ[X]} (h : Dom f g) (n : ℕ) : Dom (f ^ n) (g ^ n) := by
  induction n with
  | zero =>
    intro l
    simp only [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

lemma Dom.prod {ι : Type*} (s : Finset ι) {f : ι → ℂ[X]} {g : ι → ℝ[X]}
    (h : ∀ i ∈ s, Dom (f i) (g i)) : Dom (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro l
    simp only [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma Dom.X_sub_C {a : ℂ} {b : ℝ} (h : ‖a‖ ≤ b) : Dom (X - C a) (X + C b) := by
  intro l
  rcases l with _ | _ | l
  · simpa [coeff_X, coeff_C] using h
  · simp [coeff_X]
  · simp [coeff_X]

lemma Dom.divX_iter {f : ℂ[X]} {g : ℝ[X]} (h : Dom f g) (n : ℕ) :
    Dom (divX^[n] f) (divX^[n] g) := by
  intro l
  rw [coeff_iterate_divX, coeff_iterate_divX]
  exact h _

lemma Dom.natDegree_le {f : ℂ[X]} {g : ℝ[X]} (h : Dom f g) : f.natDegree ≤ g.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  have := h N
  rw [coeff_eq_zero_of_natDegree_lt hN] at this
  simpa using this

lemma Dom.eval {f : ℂ[X]} {g : ℝ[X]} (h : Dom f g) (w : ℂ) : ‖f.eval w‖ ≤ g.eval ‖w‖ := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h.natDegree_le),
    eval_eq_sum_range' (n := g.natDegree + 1) (Nat.lt_succ_self _)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => ?_))
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (h l) (by positivity)

lemma eval_split {R : Type*} [CommSemiring R] (f : R[X]) (n : ℕ) (x : R) :
    f.eval x = ∑ l ∈ Finset.range n, f.coeff l * x ^ l + x ^ n * (divX^[n] f).eval x := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have h0 : f.eval x = f.coeff 0 + x * (divX f).eval x := by
      have h := congrArg (Polynomial.eval x) (X_mul_divX_add f)
      simp only [eval_add, eval_mul, eval_X, eval_C] at h
      rw [← h]
      ring
    have h1 := ih (divX f)
    rw [Function.iterate_succ_apply, Finset.sum_range_succ', h0, h1]
    simp only [coeff_divX, pow_zero, mul_one, mul_add, Finset.mul_sum]
    have : ∀ l ∈ Finset.range n, x * (f.coeff (l + 1) * x ^ l) = f.coeff (l + 1) * x ^ (l + 1) := by
      intro l _; ring
    rw [Finset.sum_congr rfl this]
    ring

lemma pow_mul_eval_divX_le {g : ℝ[X]} (hg : ∀ l, 0 ≤ g.coeff l) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x ^ n * (divX^[n] g).eval x ≤ g.eval x := by
  rw [eval_split g n x]
  have : 0 ≤ ∑ l ∈ Finset.range n, g.coeff l * x ^ l :=
    Finset.sum_nonneg (fun l _ => mul_nonneg (hg l) (pow_nonneg hx l))
  linarith

end Singmaster.SqrtLog.Lemma51
