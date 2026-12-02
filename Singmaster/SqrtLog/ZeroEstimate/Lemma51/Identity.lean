/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.ZeroEstimate.Lemma51.Algebra

/-!
# Lemma 5.1: the partial-fraction identity

For `χ = ∏_h (X - c_h)^{ν_h}`, `Y(w) = ∑_{j,p} r_{jp} p! (w - c_j)^{-p-1}` and the shifts
`χ_t = divX^[t+1] χ` (the polynomial `∑_{l > t} a_l X^{l-t-1}`), we have
`χ(w) Y(w) = ∑_{t < ν} y_t χ_t(w)` with `y_t = ∑_{j,p} r_{jp} t^{\underline p} c_j^{t-p}`.
-/

namespace Singmaster.SqrtLog.Lemma51

open Polynomial

section Id

variable {ι : Type*} [Fintype ι]

/-- The characteristic polynomial `∏_h (X - c_h)^{ν_h}`. -/
noncomputable def chi (c : ι → ℂ) (ν : ι → ℕ) : ℂ[X] := ∏ h, (X - C (c h)) ^ ν h

/-- The tail `χ_t = ∑_{l > t} a_l X^{l-t-1}` of a polynomial. -/
noncomputable def chiTail (χ : ℂ[X]) (t : ℕ) : ℂ[X] := divX^[t + 1] χ

/-- The Laplace transform `Y(w) = ∑_{j,p} r_{jp} p! (w - c_j)^{-p-1}`. -/
noncomputable def Yfun (c : ι → ℂ) (ν : ι → ℕ) (r : ι → ℕ → ℂ) (w : ℂ) : ℂ :=
  ∑ j, ∑ p ∈ Finset.range (ν j), r j p * (p.factorial : ℂ) * ((w - c j) ^ (p + 1))⁻¹

/-- The Taylor data `y_t = ∑_{j,p} r_{jp} t^{\underline p} c_j^{t-p}`. -/
noncomputable def yco (c : ι → ℂ) (ν : ι → ℕ) (r : ι → ℕ → ℂ) (t : ℕ) : ℂ :=
  ∑ j, ∑ p ∈ Finset.range (ν j), r j p * (t.descFactorial p : ℂ) * c j ^ (t - p)

lemma chi_monic (c : ι → ℂ) (ν : ι → ℕ) : (chi c ν).Monic :=
  monic_prod_of_monic _ _ (fun h _ => (monic_X_sub_C (c h)).pow _)

lemma natDegree_chi (c : ι → ℂ) (ν : ι → ℕ) : (chi c ν).natDegree = ∑ h, ν h := by
  unfold chi
  rw [natDegree_prod_of_monic _ _ (fun h _ => (monic_X_sub_C (c h)).pow _)]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [(monic_X_sub_C (c h)).natDegree_pow, natDegree_X_sub_C, mul_one]

lemma chiTail_eq_zero (χ : ℂ[X]) (t : ℕ) (ht : χ.natDegree ≤ t) : chiTail χ t = 0 := by
  ext l
  rw [chiTail, coeff_iterate_divX]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma quot_poly (c : ℂ) (p : ℕ) (Q : ℂ[X]) (n : ℕ) (hn : Q.natDegree < n) :
    Q = ∑ i ∈ Finset.range n, C (((i + p).choose p : ℕ) * c ^ i : ℂ) *
      divX^[i + p + 1] ((X - C c) ^ (p + 1) * Q) := by
  ext m
  rw [finsetSum_coeff, quot_coeff c p Q n hn m]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [coeff_C_mul, coeff_iterate_divX, show m + (i + p + 1) = m + i + p + 1 by ring]

lemma chi_eq_pow_mul (c : ι → ℂ) (ν : ι → ℕ) (j : ι) (p : ℕ) (hp : p < ν j) :
    ∃ Q : ℂ[X], chi c ν = (X - C (c j)) ^ (p + 1) * Q := by
  classical
  refine ⟨(X - C (c j)) ^ (ν j - (p + 1)) * ∏ h ∈ Finset.univ.erase j, (X - C (c h)) ^ ν h, ?_⟩
  unfold chi
  rw [← Finset.mul_prod_erase Finset.univ (fun h => (X - C (c h)) ^ ν h) (Finset.mem_univ j),
    ← mul_assoc, ← pow_add, show p + 1 + (ν j - (p + 1)) = ν j by omega]

lemma pole_term (c : ι → ℂ) (ν : ι → ℕ) (j : ι) (p : ℕ) (hp : p < ν j) (w : ℂ)
    (hw : (chi c ν).eval w ≠ 0) :
    ((w - c j) ^ (p + 1))⁻¹ * (chi c ν).eval w * (p.factorial : ℂ) =
      ∑ t ∈ Finset.range (natDegree (chi c ν)),
        (t.descFactorial p : ℂ) * c j ^ (t - p) * (chiTail (chi c ν) t).eval w := by
  obtain ⟨Q, hQ⟩ := chi_eq_pow_mul c ν j p hp
  set χ := chi c ν with hχ
  have hmonic : χ ≠ 0 := (chi_monic c ν).ne_zero
  have hwc : w - c j ≠ 0 := by
    intro h
    apply hw
    rw [hQ]
    simp [eval_mul, h]
  have hQdeg : Q.natDegree ≤ χ.natDegree := by
    refine natDegree_le_of_dvd ⟨(X - C (c j)) ^ (p + 1), ?_⟩ hmonic
    rw [hQ, mul_comm]
  have hQ1 := quot_poly (c j) p Q (χ.natDegree + 1) (by omega)
  rw [← hQ] at hQ1
  have hev : Q.eval w = ((w - c j) ^ (p + 1))⁻¹ * χ.eval w := by
    rw [hQ, eval_mul]
    simp only [eval_pow, eval_sub, eval_X, eval_C]
    field_simp
  rw [← hev]
  conv_lhs => rw [hQ1]
  rw [eval_finsetSum, Finset.sum_mul]
  set N := χ.natDegree with hN
  have h1 : ∀ i ∈ Finset.range (N + 1), eval w (C (((i + p).choose p : ℕ) *
      c j ^ i : ℂ) * divX^[i + p + 1] χ) * (p.factorial : ℂ) =
      ((i + p).descFactorial p : ℂ) * c j ^ ((i + p) - p) * (chiTail χ (i + p)).eval w := by
    intro i _
    rw [eval_mul, eval_C, Nat.descFactorial_eq_factorial_mul_choose, Nat.add_sub_cancel]
    unfold chiTail
    push_cast
    ring
  rw [Finset.sum_congr rfl h1]
  have h2 : ∑ t ∈ Finset.range (N + 1 + p),
      (t.descFactorial p : ℂ) * c j ^ (t - p) * (chiTail χ t).eval w =
      ∑ i ∈ Finset.range (N + 1), ((i + p).descFactorial p : ℂ) * c j ^ ((i + p) - p) *
        (chiTail χ (i + p)).eval w := by
    rw [add_comm (N + 1) p, Finset.sum_range_add]
    have : ∑ x ∈ Finset.range p, (x.descFactorial p : ℂ) * c j ^ (x - p) *
        (chiTail χ x).eval w = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hx)]
      simp
    rw [this, zero_add]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [add_comm p i]
  rw [← h2]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro t ht
    simp only [Finset.mem_range] at ht ⊢
    omega
  · intro t _ ht
    rw [chiTail_eq_zero χ t (by simpa using ht)]
    simp

lemma chi_Y (c : ι → ℂ) (ν : ι → ℕ) (r : ι → ℕ → ℂ) (w : ℂ) (hw : (chi c ν).eval w ≠ 0) :
    Yfun c ν r w * (chi c ν).eval w =
      ∑ t ∈ Finset.range (∑ h, ν h), yco c ν r t * (chiTail (chi c ν) t).eval w := by
  unfold Yfun yco
  rw [Finset.sum_mul]
  have : ∀ j : ι, (∑ p ∈ Finset.range (ν j), r j p * (p.factorial : ℂ) *
      ((w - c j) ^ (p + 1))⁻¹) * (chi c ν).eval w =
      ∑ p ∈ Finset.range (ν j), r j p * ∑ t ∈ Finset.range (∑ h, ν h),
        (t.descFactorial p : ℂ) * c j ^ (t - p) * (chiTail (chi c ν) t).eval w := by
    intro j
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [← natDegree_chi c ν, ← pole_term c ν j p (Finset.mem_range.mp hp) w hw]
    ring
  rw [Finset.sum_congr rfl (fun j _ => this j)]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun j _ => Finset.sum_comm), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun p _ => by ring)))

end Id

end Singmaster.SqrtLog.Lemma51
