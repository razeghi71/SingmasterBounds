/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.Statements

/-!
# Kernel vector from vanishing of all row-selection determinants

If every square selection of rows (repetitions allowed) from a family `r : P → ι → ℂ` has zero
determinant, then some nonzero vector is orthogonal to all rows.
-/

namespace Singmaster.SqrtLog

theorem curve_exists_kernel {ι P : Type*} [Fintype ι] [DecidableEq ι]
    (r : P → ι → ℂ) (h : ∀ s : ι → P, (Matrix.of fun i j => r (s i) j).det = 0) :
    ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ p, ∑ j, r p j * v j = 0 := by
  by_contra hcon
  have htop : Submodule.span ℂ (Set.range r) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    apply hcon
    refine ⟨fun j => f (fun k => if j = k then 1 else 0), ?_, ?_⟩
    · intro hv
      apply hf0
      refine LinearMap.ext fun x => ?_
      have := LinearMap.pi_apply_eq_sum_univ f x
      have hv' : ∀ i, f (fun k => if i = k then 1 else 0) = 0 := fun i => congrFun hv i
      simp only [smul_eq_mul, hv', mul_zero, Finset.sum_const_zero] at this
      simpa using this
    · intro p
      have hp : f (r p) = 0 :=
        hf (Submodule.subset_span (Set.mem_range_self p))
      have := LinearMap.pi_apply_eq_sum_univ f (r p)
      rw [hp] at this
      simpa using this.symm
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℂ (Set.range r)
  have hbtop : Submodule.span ℂ b = ⊤ := by rw [hspan, htop]
  have : Finite b := hli.finite
  have : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = Fintype.card ι := by
    have hbasis := Module.Basis.mk hli (by rw [Subtype.range_coe, hbtop])
    simpa using (Module.finrank_eq_card_basis hbasis).symm.trans (by simp)
  classical
  let e : ι ≃ b := Fintype.equivOfCardEq hcard.symm
  have hex : ∀ i, ∃ p, r p = (e i).1 := fun i => hb (e i).2
  choose s hs using hex
  have hli' : LinearIndependent ℂ (fun i => r (s i)) := by
    have := hli.comp e e.injective
    simpa [Function.comp_def, hs] using this
  have hdet : IsUnit (Matrix.of fun i j => r (s i) j) :=
    (Matrix.linearIndependent_row_iff_isUnit).1 hli'
  exact (isUnit_iff_ne_zero.1 ((Matrix.isUnit_iff_isUnit_det _).1 hdet)) (h s)

end Singmaster.SqrtLog
