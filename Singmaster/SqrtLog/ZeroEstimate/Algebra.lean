/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.ZeroEstimate.Defs

/-!
# The polynomials `Q_j` of W (6.1)

We construct `Q_j = ∑_b C(b,j) e^{-j} ((1-X)/2)^{b-j} X^{k-b} Â_b` where `Â_b` is the
reflection of `A_b`, and verify the identity of `AlgebraQStatement`.
-/

namespace Singmaster.SqrtLog

open Polynomial

/-- Extension of `A : Fin (k+1) → ℂ[X]` to `ℕ` by zero. -/
private noncomputable def extA {k : ℕ} (A : Fin (k + 1) → ℂ[X]) (n : ℕ) : ℂ[X] :=
  if h : n < k + 1 then A ⟨n, h⟩ else 0

private lemma extA_of_lt {k : ℕ} (A : Fin (k + 1) → ℂ[X]) {n : ℕ} (h : n < k + 1) :
    extA A n = A ⟨n, h⟩ := by
  simp [extA, h]

private lemma eval_reflect_mul {f : ℂ[X]} {d : ℕ} (hf : f.natDegree ≤ d) {u : ℂ}
    (hu : u ≠ 0) : u ^ d * f.eval u⁻¹ = (reflect d f).eval u := by
  have hinv : Invertible u⁻¹ := invertibleOfNonzero (inv_ne_zero hu)
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) u⁻¹ d f hf
  have h2 : ⅟(u⁻¹) = u := by
    rw [invOf_eq_inv, inv_inv]
  rw [h2] at h
  simp only [eval₂_id, inv_pow] at h
  rw [← h]
  field_simp

/-- The polynomial `Q_j`. -/
private noncomputable def Qpoly (k d : ℕ) (A : Fin (k + 1) → ℂ[X]) (j : ℕ) : ℂ[X] :=
  ∑ b ∈ Finset.range (k + 1),
    C (((b.choose j : ℕ) : ℂ) * (Complex.exp 1)⁻¹ ^ j) *
      (C (1 / 2 : ℂ) * (1 - X)) ^ (b - j) * X ^ (k - b) * reflect d (extA A b)

private lemma natDegree_Qpoly_le (k d : ℕ) (A : Fin (k + 1) → ℂ[X])
    (hA : ∀ b, (A b).natDegree ≤ d) (j : ℕ) : (Qpoly k d A j).natDegree ≤ d + k := by
  unfold Qpoly
  refine natDegree_sum_le_of_forall_le _ _ fun b hb => ?_
  have hb' : b < k + 1 := Finset.mem_range.1 hb
  have hbk : b ≤ k := Nat.lt_succ_iff.1 hb'
  have hAb : (extA A b).natDegree ≤ d := by
    rw [extA_of_lt A hb']; exact hA _
  by_cases hj : j ≤ b
  · have h1 : (C (1 / 2 : ℂ) * (1 - X : ℂ[X])).natDegree ≤ 1 := by
      refine (natDegree_C_mul_le _ _).trans ?_
      refine (natDegree_sub_le _ _).trans ?_
      simp
    have h2 : ((C (1 / 2 : ℂ) * (1 - X : ℂ[X])) ^ (b - j)).natDegree ≤ b - j :=
      (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (b - j) h1)
    have h3 : (reflect d (extA A b)).natDegree ≤ d := by
      refine natDegree_reflect_le.trans ?_
      simp [hAb]
    have hP : (C (((b.choose j : ℕ) : ℂ) * (Complex.exp 1)⁻¹ ^ j) *
        (C (1 / 2 : ℂ) * (1 - X : ℂ[X])) ^ (b - j)).natDegree ≤ b - j :=
      (natDegree_C_mul_le _ _).trans h2
    have hX : ((X : ℂ[X]) ^ (k - b)).natDegree ≤ k - b := by simp
    calc _ ≤ (C (((b.choose j : ℕ) : ℂ) * (Complex.exp 1)⁻¹ ^ j) *
          (C (1 / 2 : ℂ) * (1 - X : ℂ[X])) ^ (b - j) * X ^ (k - b)).natDegree +
          (reflect d (extA A b)).natDegree := natDegree_mul_le
      _ ≤ ((b - j) + (k - b)) + d :=
        add_le_add ((natDegree_mul_le).trans (add_le_add hP hX)) h3
      _ ≤ d + k := by omega
  · have : b.choose j = 0 := Nat.choose_eq_zero_of_lt (not_le.1 hj)
    simp [this]

private lemma Qpoly_ne_zero (k d : ℕ) (A : Fin (k + 1) → ℂ[X])
    (hA : ∃ b, A b ≠ 0) : ∃ j : Fin (k + 1), Qpoly k d A j ≠ 0 := by
  classical
  -- largest `b` with `A b ≠ 0`
  obtain ⟨b0, hb0, hmax⟩ : ∃ b0 : Fin (k + 1), A b0 ≠ 0 ∧ ∀ b : Fin (k + 1), A b ≠ 0 → b ≤ b0 := by
    obtain ⟨b, hb⟩ := hA
    have hne : (Finset.univ.filter fun b : Fin (k + 1) => A b ≠ 0).Nonempty :=
      ⟨b, by simp [hb]⟩
    refine ⟨(Finset.univ.filter fun b : Fin (k + 1) => A b ≠ 0).max' hne, ?_, ?_⟩
    · have := Finset.max'_mem _ hne
      simpa using this
    · intro b hb
      exact Finset.le_max' _ b (by simp [hb])
  refine ⟨b0, ?_⟩
  unfold Qpoly
  have hb0k : (b0 : ℕ) < k + 1 := b0.2
  rw [Finset.sum_eq_single (b0 : ℕ)]
  · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
    rw [extA_of_lt A hb0k]
    have hne : reflect d (A ⟨b0, hb0k⟩) ≠ 0 := by
      rw [Ne, reflect_eq_zero_iff]; simpa using hb0
    have hC : C ((Complex.exp 1)⁻¹ ^ (b0 : ℕ)) ≠ 0 := by
      rw [Ne, C_eq_zero]; exact pow_ne_zero _ (inv_ne_zero (Complex.exp_ne_zero 1))
    exact mul_ne_zero (mul_ne_zero hC (pow_ne_zero _ X_ne_zero)) hne
  · intro b hb hne
    have hb' : b < k + 1 := Finset.mem_range.1 hb
    rcases lt_or_gt_of_ne hne with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · have : extA A b = 0 := by
        rw [extA_of_lt A hb']
        by_contra hcon
        have := hmax ⟨b, hb'⟩ hcon
        exact absurd (Fin.le_def.1 this) (by simpa using h)
      simp [this]
  · intro h
    exact absurd (Finset.mem_range.2 hb0k) h

private lemma Qpoly_identity (k d : ℕ) (A : Fin (k + 1) → ℂ[X])
    (hA : ∀ b, (A b).natDegree ≤ d) (u Y : ℂ) (hu : u ≠ 0) :
    u ^ (d + k) * ∑ b : Fin (k + 1),
        (A b).eval u⁻¹ * (u⁻¹ * ((1 - u) / 2 + Y / Complex.exp 1)) ^ (b : ℕ) =
      ∑ j : Fin (k + 1), (Qpoly k d A j).eval u * Y ^ (j : ℕ) := by
  set c : ℂ := (1 - u) / 2 with hc
  have e1 : ∑ b : Fin (k + 1),
      (A b).eval u⁻¹ * (u⁻¹ * (c + Y / Complex.exp 1)) ^ (b : ℕ) =
      ∑ b ∈ Finset.range (k + 1),
        (extA A b).eval u⁻¹ * (u⁻¹ * (c + Y / Complex.exp 1)) ^ b := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun b => (extA A b).eval u⁻¹ * (u⁻¹ * (c + Y / Complex.exp 1)) ^ b) (k + 1)]
    exact Finset.sum_congr rfl fun b _ => by rw [extA_of_lt A b.2]
  have e2 : ∑ j : Fin (k + 1), (Qpoly k d A j).eval u * Y ^ (j : ℕ) =
      ∑ j ∈ Finset.range (k + 1), (Qpoly k d A j).eval u * Y ^ j :=
    Fin.sum_univ_eq_sum_range (fun j => (Qpoly k d A j).eval u * Y ^ j) (k + 1)
  rw [e1, e2, Finset.mul_sum]
  have key : ∀ b ∈ Finset.range (k + 1),
      u ^ (d + k) * ((extA A b).eval u⁻¹ * (u⁻¹ * (c + Y / Complex.exp 1)) ^ b) =
      ∑ j ∈ Finset.range (k + 1),
        (((b.choose j : ℕ) : ℂ) * (Complex.exp 1)⁻¹ ^ j * c ^ (b - j) * u ^ (k - b) *
          (reflect d (extA A b)).eval u) * Y ^ j := by
    intro b hb
    have hb' : b < k + 1 := Finset.mem_range.1 hb
    have hbk : b ≤ k := Nat.lt_succ_iff.1 hb'
    have hAb : (extA A b).natDegree ≤ d := by
      rw [extA_of_lt A hb']; exact hA _
    have h1 := eval_reflect_mul hAb hu
    have h2 : u ^ k * u⁻¹ ^ b = u ^ (k - b) := by
      have : u ^ k = u ^ (k - b) * u ^ b := by rw [← pow_add, Nat.sub_add_cancel hbk]
      rw [this, inv_pow]
      field_simp
    have h3 : u ^ (d + k) * ((extA A b).eval u⁻¹ * (u⁻¹ * (c + Y / Complex.exp 1)) ^ b) =
        (reflect d (extA A b)).eval u * u ^ (k - b) * (c + Y / Complex.exp 1) ^ b := by
      rw [← h1, ← h2, mul_pow, pow_add]
      ring
    rw [h3, add_comm c, add_pow, Finset.mul_sum]
    have hsub : Finset.range (b + 1) ⊆ Finset.range (k + 1) :=
      Finset.range_subset_range.2 (by omega)
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_eq_mul_inv, mul_pow]
      ring
    · intro j _ hj
      have : b.choose j = 0 := Nat.choose_eq_zero_of_lt (by simpa using hj)
      simp [this]
  rw [Finset.sum_congr rfl key, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Qpoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X,
    Finset.sum_mul, hc]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- **W (6.1).** The polynomials `Q_j`. -/
theorem algebraQ : AlgebraQStatement := by
  intro k d A hA hne
  exact ⟨fun j => Qpoly k d A j, fun j => natDegree_Qpoly_le k d A hA j,
    Qpoly_ne_zero k d A hne, fun u Y hu => Qpoly_identity k d A hA u Y hu⟩

end Singmaster.SqrtLog
