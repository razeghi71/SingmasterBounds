/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.ZeroEstimate.Defs

/-!
# Jensen counting and Lagrange interpolation bounds

Two ingredients of W Proposition 6.1 (p. 10-11): the Jensen bound on the number of zeros of a
holomorphic function in a half-radius disc (`jensenCount`), and the size of the Lagrange
interpolation polynomial on a separated set (`lagrangeBound`).
-/

namespace Singmaster.SqrtLog

open Metric Polynomial

/-- **Jensen counting**. -/
theorem jensenCount : JensenCountStatement := by
  intro f c r a B S hr hf ha haB hfc hB hS
  obtain ⟨V, hV, hsub, hdiff⟩ := hf
  have hr' : |r| = r := abs_of_pos hr
  have han : AnalyticOnNhd ℂ f V := hdiff.analyticOnNhd hV
  set g : ℂ → ℂ := fun z => f z / (a : ℂ) with hg
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hgan : AnalyticOnNhd ℂ g (closedBall c |r|) := by
    rw [hr']
    intro z hz
    exact (han z (hsub hz)).div analyticAt_const haC
  have hnorm : ∀ z, ‖g z‖ = ‖f z‖ / a := by
    intro z
    simp [hg, abs_of_pos ha]
  have hgc : g c ≠ 0 := by
    intro h
    have := hnorm c
    rw [h, norm_zero] at this
    have h2 : a ≤ ‖f c‖ := hfc
    have : ‖f c‖ = 0 := by
      field_simp at this
      linarith
    linarith
  have hM : 1 ≤ B / a := by rw [le_div_iff₀ ha]; linarith
  have hbd : ∀ z ∈ sphere c |r|, ‖g z‖ ≤ B / a := by
    intro z hz
    rw [hr'] at hz
    rw [hnorm]
    exact div_le_div_of_nonneg_right (hB z hz) ha.le
  have hr2 : |r / 2| = r / 2 := abs_of_pos (by linarith)
  have key := AnalyticOnNhd.sum_divisor_le (c := c) (r := r / 2) (R := r) (M := B / a)
    (f := g) (by rw [hr2]; linarith) (by rw [hr2, hr']; linarith) hM hgan hgc hbd
  have hlog2 : Real.log (r / (r / 2)) = Real.log 2 := by
    congr 1; field_simp
  rw [hlog2] at key
  have hgcn : ‖g c‖ = ‖f c‖ / a := hnorm c
  have hmono : Real.log ((B / a) / ‖g c‖) ≤ Real.log (B / a) := by
    have hpos : 0 < ‖g c‖ := norm_pos_iff.mpr hgc
    have h1 : 1 ≤ ‖g c‖ := by
      rw [hgcn, le_div_iff₀ ha]; linarith
    apply Real.log_le_log (by positivity)
    exact div_le_self (by positivity) h1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- count the zeros
  have hconn : IsPreconnected (closedBall c |r|) := (convex_closedBall c |r|).isPreconnected
  have hord_c : analyticOrderAt g c ≠ ⊤ := by
    rw [(hgan c (by simp)).analyticOrderAt_eq_zero.mpr hgc]
    simp
  have hdiv : ∀ z ∈ S, (1 : ℤ) ≤ MeromorphicOn.divisor g (closedBall c |r / 2|) z := by
    intro z hz
    obtain ⟨hzb, hfz⟩ := hS z hz
    have hzb' : z ∈ closedBall c |r / 2| := by rwa [hr2]
    have hzr : z ∈ closedBall c |r| := by
      rw [hr']; exact closedBall_subset_closedBall (by linarith) hzb
    have hgz : g z = 0 := by simp [hg, hfz]
    have hgan' : AnalyticAt ℂ g z := hgan z hzr
    have hne : analyticOrderAt g z ≠ ⊤ :=
      hgan.analyticOrderAt_ne_top_of_isPreconnected hconn (by simp) hzr hord_c
    have hpos : analyticOrderAt g z ≠ 0 := by
      intro h
      exact (hgan'.analyticOrderAt_eq_zero.mp h) hgz
    have hsub' : closedBall c |r / 2| ⊆ closedBall c |r| := by
      rw [hr2, hr']; exact closedBall_subset_closedBall (by linarith)
    have hgan2 : AnalyticOnNhd ℂ g (closedBall c |r / 2|) := hgan.mono hsub'
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hgan2 hzb']
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hn]
    have hn0 : n ≠ 0 := by
      intro h0; apply hpos; rw [← hn, h0]; rfl
    have : (((n : ℕ∞)).map (↑) : WithTop ℤ) = ((n : ℤ) : WithTop ℤ) := by
      exact WithTop.map_coe _ _
    rw [this]
    simp only [WithTop.untop₀_coe]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hsub' : closedBall c |r / 2| ⊆ closedBall c |r| := by
    rw [hr2, hr']; exact closedBall_subset_closedBall (by linarith)
  have hgan2 : AnalyticOnNhd ℂ g (closedBall c |r / 2|) := hgan.mono hsub'
  have hfin := (MeromorphicOn.divisor g (closedBall c |r / 2|)).finiteSupport
    (isCompact_closedBall ..)
  have hnn : ∀ u, 0 ≤ MeromorphicOn.divisor g (closedBall c |r / 2|) u :=
    fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hgan2 u
  have h1 : ∑ u ∈ S, MeromorphicOn.divisor g (closedBall c |r / 2|) u
      ≤ ∑ᶠ u, MeromorphicOn.divisor g (closedBall c |r / 2|) u := by
    rw [finsum_eq_sum_of_support_subset _
      (s := hfin.toFinset ∪ S) (fun u hu => Finset.mem_union_left _ (hfin.mem_toFinset.mpr hu))]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      (fun u _ _ => hnn u)
  have h2 : ((S.card : ℤ)) ≤ ∑ᶠ u, MeromorphicOn.divisor g (closedBall c |r / 2|) u := by
    calc (S.card : ℤ) = ∑ _u ∈ S, (1 : ℤ) := by simp
      _ ≤ ∑ u ∈ S, MeromorphicOn.divisor g (closedBall c |r / 2|) u := Finset.sum_le_sum hdiv
      _ ≤ _ := h1
  have h3 : (S.card : ℝ) ≤ Real.log (B / a / ‖g c‖) / Real.log 2 :=
    le_trans (by exact_mod_cast h2) key
  rw [le_div_iff₀ hl2] at h3
  exact h3.trans hmono

/-- **Lagrange interpolation bound**. -/
theorem lagrangeBound : LagrangeBoundStatement := by
  intro G S γ x hx hγ hS hsep hG
  refine ⟨Lagrange.interpolate S (id : ℂ → ℂ) G, ?_, ?_⟩
  · intro s hs
    exact Lagrange.eval_interpolate_at_node (v := (id : ℂ → ℂ)) G Function.injective_id.injOn hs
  · intro s hs4
    have hx0 : 0 < x := by linarith
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    have hterm : ∀ z ∈ S,
        ‖(Polynomial.C (G z) * Lagrange.basis S id z).eval s‖ ≤ γ * x ^ S.card := by
      intro z hz
      rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, Lagrange.basis, Polynomial.eval_prod]
      have hb : ∀ j ∈ S.erase z, ‖(Lagrange.basisDivisor (id z) (id j)).eval s‖ ≤ x := by
        intro j hj
        have hjz : j ≠ z := Finset.ne_of_mem_erase hj
        have hjS : j ∈ S := Finset.mem_of_mem_erase hj
        have hsep' := hsep z hz j hjS hjz.symm
        have hpos : 0 < ‖z - j‖ := lt_of_lt_of_le (by positivity) hsep'
        simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_X, id, norm_mul, norm_inv]
        have h1 : ‖s - j‖ ≤ 13 / 3 := by
          calc ‖s - j‖ ≤ ‖s‖ + ‖j‖ := norm_sub_le _ _
            _ ≤ 4 + 1 / 3 := add_le_add hs4 (hS j hjS)
            _ = 13 / 3 := by norm_num
        have h2 : ‖z - j‖⁻¹ ≤ x / 5 := by
          rw [inv_le_comm₀ hpos (by positivity)]
          calc (x / 5)⁻¹ = 5 / x := by field_simp
            _ ≤ _ := hsep'
        calc ‖z - j‖⁻¹ * ‖s - j‖ ≤ (x / 5) * (13 / 3) :=
              mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
          _ ≤ x := by linarith
      rw [norm_prod]
      have hprod : ∏ j ∈ S.erase z, ‖(Lagrange.basisDivisor (id z) (id j)).eval s‖
          ≤ x ^ S.card := by
        calc _ ≤ ∏ _j ∈ S.erase z, x :=
              Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j hj => hb j hj)
          _ = x ^ (S.card - 1) := by rw [Finset.prod_const, Finset.card_erase_of_mem hz]
          _ ≤ x ^ S.card := pow_le_pow_right₀ hx (Nat.sub_le _ _)
      exact mul_le_mul (hG z hz) hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _) hγ
    calc ‖∑ z ∈ S, (Polynomial.C (G z) * Lagrange.basis S id z).eval s‖
        ≤ ∑ z ∈ S, ‖(Polynomial.C (G z) * Lagrange.basis S id z).eval s‖ := norm_sum_le _ _
      _ ≤ ∑ _z ∈ S, γ * x ^ S.card := Finset.sum_le_sum hterm
      _ = S.card * γ * x ^ S.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end Singmaster.SqrtLog
