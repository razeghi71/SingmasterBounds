/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Mathlib

/-!
# A Schwarz lemma for interpolation determinants

Let `f_k` (`k` in a finite type `ι` of size `D`) be holomorphic on the closed disc of radius `R`
about `x`, with `|f_k| ≤ M_k` there. For points `p_l` within distance `r ≤ R` of `x`,
`curve_schwarz` bounds the determinant `det [f_k (p_l)]` by
`(r / R) ^ (D (D - 1) / 2) * D! * ∏ M_k`.

The proof rescales the points: `ζ ↦ det [f_k (x + ζ (p_l - x))]` is holomorphic on
`|ζ| ≤ R / r`. Each `f_k` is written as a Taylor polynomial of degree `< D` at `x` plus
`(z - x) ^ D` times a holomorphic remainder (iterating `dslope`). Expanding the determinant
multilinearly in its rows, a term with two rows taken from the same Taylor monomial of degree
`< D` vanishes, and every other term carries a factor `ζ ^ W`, `W = D (D - 1) / 2`. Hence the
determinant is `ζ ^ W * g ζ` with `g` holomorphic, and the maximum modulus principle for `g` on
the disc `|ζ| < R / r`, together with the Leibniz bound `D! ∏ M_k` on the circle, gives the claim
at `ζ = 1`.
-/

namespace Singmaster.SqrtLog

open Metric

/-- A finite product of functions differentiable on `s` is differentiable on `s`. -/
private lemma diffOn_finset_prod {s : Set ℂ} {α : Type*} (t : Finset α) (f : α → ℂ → ℂ)
    (h : ∀ a ∈ t, DifferentiableOn ℂ (f a) s) :
    DifferentiableOn ℂ (fun ζ => ∏ a ∈ t, f a ζ) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- A determinant whose entries are differentiable on `s` is differentiable on `s`. -/
private lemma diffOn_det {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Set ℂ}
    (m : ι → ι → ℂ → ℂ) (h : ∀ i j, DifferentiableOn ℂ (m i j) s) :
    DifferentiableOn ℂ (fun ζ => (Matrix.of fun i j => m i j ζ).det) s := by
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact DifferentiableOn.fun_sum fun σ _ =>
    (differentiableOn_const _).mul (diffOn_finset_prod _ _ fun i _ => h _ _)

/-- Leibniz bound for a determinant whose `j`-th column is bounded by `B j`. -/
private lemma norm_det_le_of_col {ι : Type*} [Fintype ι] [DecidableEq ι] (m : Matrix ι ι ℂ)
    (B : ι → ℝ) (h : ∀ i j, ‖m i j‖ ≤ B j) :
    ‖m.det‖ ≤ (Fintype.card ι).factorial * ∏ j, B j := by
  rw [Matrix.det_apply']
  calc ‖∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, m (σ i) i‖
      ≤ ∑ σ : Equiv.Perm ι, ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, m (σ i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ j, B j := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [norm_mul, norm_prod]
        have h1 : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h' | h' <;> simp [h']
        rw [h1, one_mul]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)
    _ = _ := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm]

/-- Taylor expansion with holomorphic remainder, obtained by iterating `dslope`. -/
private lemma taylor_dslope (c : ℂ) {R : ℝ} (hR : 0 < R) (N : ℕ) :
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (closedBall c R) →
      ∃ (a : ℕ → ℂ) (ρ : ℂ → ℂ), DifferentiableOn ℂ ρ (closedBall c R) ∧
        ∀ z ∈ closedBall c R,
          f z = ∑ n ∈ Finset.range N, a n * (z - c) ^ n + (z - c) ^ N * ρ z := by
  induction N with
  | zero => exact fun f hf => ⟨0, f, hf, fun z _ => by simp⟩
  | succ N ih =>
    intro f hf
    have hd : DifferentiableOn ℂ (dslope f c) (closedBall c R) :=
      (Complex.differentiableOn_dslope (closedBall_mem_nhds c hR)).2 hf
    obtain ⟨a, ρ, hρ, h⟩ := ih (dslope f c) hd
    refine ⟨fun n => Nat.casesOn n (f c) a, ρ, hρ, fun z hz => ?_⟩
    have h1 := sub_smul_dslope f c z
    rw [smul_eq_mul] at h1
    have h2 := h z hz
    have h4 : (z - c) * ∑ n ∈ Finset.range N, a n * (z - c) ^ n =
        ∑ n ∈ Finset.range N, a n * (z - c) ^ (n + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
    rw [Finset.sum_range_succ']
    change f z = ∑ k ∈ Finset.range N, a k * (z - c) ^ (k + 1) + f c * (z - c) ^ 0 +
      (z - c) ^ (N + 1) * ρ z
    rw [h2] at h1
    linear_combination (-1 : ℂ) * h1 + h4

/-- Distinct naturals have large sum: `k² ≤ 2 ∑ + k` for a finset of `k` naturals. -/
private lemma sq_card_le_sum (t : Finset ℕ) : t.card * t.card ≤ 2 * ∑ x ∈ t, x + t.card := by
  refine Finset.induction_on_max t (by simp) ?_
  intro a t ha ih
  have hnot : a ∉ t := fun h => lt_irrefl _ (ha a h)
  have hcard : t.card ≤ a := by
    have h1 : t ⊆ Finset.range a := fun x hx => Finset.mem_range.2 (ha x hx)
    simpa using Finset.card_le_card h1
  rw [Finset.sum_insert hnot, Finset.card_insert_of_notMem hnot]
  nlinarith

/-- If the repeated values of `e` are all `≥ D = |ι|`, then `∑ e ≥ D (D - 1) / 2`. -/
private lemma card_sq_le_sum {ι : Type*} [Fintype ι] (e : ι → ℕ)
    (h : ∀ i i', i ≠ i' → e i = e i' → Fintype.card ι ≤ e i) :
    Fintype.card ι * Fintype.card ι ≤ 2 * ∑ i, e i + Fintype.card ι := by
  classical
  set D := Fintype.card ι with hD
  set T := Finset.univ.filter fun i => e i < D with hT
  set U := Finset.univ.filter fun i => ¬ e i < D with hU
  have hinj : Set.InjOn e T := by
    intro i hi i' hi' hii'
    by_contra hne
    have h1 := h i i' hne hii'
    have h2 : e i < D := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
    omega
  have h1 : T.card * T.card ≤ 2 * ∑ i ∈ T, e i + T.card := by
    have := sq_card_le_sum (T.image e)
    rwa [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at this
  have h2 : U.card * D ≤ ∑ i ∈ U, e i := by
    calc U.card * D = ∑ _i ∈ U, D := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => not_lt.1 (Finset.mem_filter.1 hi).2
  have h3 : ∑ i ∈ T, e i + ∑ i ∈ U, e i = ∑ i, e i :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => e i < D) e
  have h4 : T.card + U.card = D := by
    rw [hD, ← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not _
  nlinarith

/-- Reformulation of `card_sq_le_sum` as a bound by `D (D - 1) / 2`. -/
private lemma half_le_sum {ι : Type*} [Fintype ι] (e : ι → ℕ)
    (h : ∀ i i', i ≠ i' → e i = e i' → Fintype.card ι ≤ e i) :
    Fintype.card ι * (Fintype.card ι - 1) / 2 ≤ ∑ i, e i := by
  have h1 := card_sq_le_sum e h
  generalize Fintype.card ι = D at h1 ⊢
  generalize ∑ i, e i = S at h1 ⊢
  rcases D with _ | D
  · simp
  · rw [Nat.add_sub_cancel]
    apply Nat.div_le_of_le_mul
    nlinarith

/-- The key factorization: the rescaled determinant vanishes to order `D (D - 1) / 2`. -/
private lemma factor_det {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → ℂ → ℂ) (c : ℂ)
    {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hφ : ∀ j, DifferentiableOn ℂ (φ j) (closedBall c R)) (z : ι → ℂ)
    (hz : ∀ i, z i ∈ closedBall c r) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (closedBall 0 (R / r)) ∧
      ∀ ζ ∈ closedBall (0 : ℂ) (R / r),
        (Matrix.of fun i j => φ j (c + ζ * (z i - c))).det =
          ζ ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) * h ζ := by
  classical
  have hR : 0 < R := hr.trans_le hrR
  set D := Fintype.card ι with hD
  set K : Set ℂ := closedBall 0 (R / r) with hK
  set w : ι → ℂ := fun i => z i - c with hw
  have hmap : ∀ ζ ∈ K, ∀ i, c + ζ * w i ∈ closedBall c R := by
    intro ζ hζ i
    have h1 : ‖ζ‖ ≤ R / r := mem_closedBall_zero_iff.1 hζ
    have h2 : ‖w i‖ ≤ r := by simpa [hw, dist_eq_norm] using hz i
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul]
    calc ‖ζ‖ * ‖w i‖ ≤ R / r * r := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = R := by field_simp
  have hdiffK : ∀ i, DifferentiableOn ℂ (fun ζ : ℂ => c + ζ * w i) K := fun i => by fun_prop
  choose a ρ hρ hexp using fun j => taylor_dslope c hR D (φ j) (hφ j)
  obtain ⟨V, hV⟩ : ∃ V : ι → ℕ → ℂ → ι → ℂ,
      ∀ i n ζ j, V i n ζ j = if n < D then a j n else ρ j (c + ζ * w i) :=
    ⟨fun i n ζ j => if n < D then a j n else ρ j (c + ζ * w i), fun _ _ _ _ => rfl⟩
  -- multilinear expansion of the determinant in its rows
  have hdet : ∀ ζ ∈ K, (Matrix.of fun i j => φ j (c + ζ * (z i - c))).det =
      ∑ e ∈ Fintype.piFinset (fun _ : ι => Finset.range (D + 1)),
        (∏ i, (ζ * w i) ^ (e i)) * (Matrix.of fun i j => V i (e i) ζ j).det := by
    intro ζ hζ
    have hrow : (Matrix.of fun i j => φ j (c + ζ * (z i - c))) =
        fun i => ∑ n ∈ Finset.range (D + 1), (ζ * w i) ^ n • V i n ζ := by
      funext i j
      have h1 := hexp j (c + ζ * w i) (hmap ζ hζ i)
      rw [add_sub_cancel_left] at h1
      simp only [Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_range_succ]
      have h2 : ∀ n ∈ Finset.range D, (ζ * w i) ^ n * V i n ζ j = a j n * (ζ * w i) ^ n :=
        fun n hn => by simp [hV, Finset.mem_range.1 hn, mul_comm]
      have h3 : V i D ζ j = ρ j (c + ζ * w i) := by simp [hV]
      rw [Finset.sum_congr rfl h2, h3]
      exact h1
    calc (Matrix.of fun i j => φ j (c + ζ * (z i - c))).det
        = Matrix.detRowAlternating (fun i => ∑ n ∈ Finset.range (D + 1),
            (ζ * w i) ^ n • V i n ζ) := by rw [← hrow]; rfl
      _ = ∑ e ∈ Fintype.piFinset (fun _ : ι => Finset.range (D + 1)),
            Matrix.detRowAlternating (fun i => (ζ * w i) ^ (e i) • V i (e i) ζ) :=
          (Matrix.detRowAlternating (R := ℂ) (n := ι)).toMultilinearMap.map_sum_finset
            (fun i n => (ζ * w i) ^ n • V i n ζ) (fun _ => Finset.range (D + 1))
      _ = _ := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [AlternatingMap.map_smul_univ]
          rfl
  -- every term is divisible by `ζ ^ W`
  have hterm : ∀ e : ι → ℕ, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h K ∧ ∀ ζ ∈ K,
      (∏ i, (ζ * w i) ^ (e i)) * (Matrix.of fun i j => V i (e i) ζ j).det =
        ζ ^ (D * (D - 1) / 2) * h ζ := by
    intro e
    by_cases hbad : ∃ i i', i ≠ i' ∧ e i = e i' ∧ e i < D
    · obtain ⟨i, i', hne, heq, hlt⟩ := hbad
      refine ⟨0, differentiableOn_const _, fun ζ _ => ?_⟩
      have : (Matrix.of fun i j => V i (e i) ζ j).det = 0 := by
        refine Matrix.det_zero_of_row_eq hne ?_
        funext j
        simp only [Matrix.of_apply, hV, ← heq, hlt, ↓reduceIte]
      simp [this]
    · push Not at hbad
      have hge : D * (D - 1) / 2 ≤ ∑ i, e i := half_le_sum e fun i i' hne heq =>
        by_contra fun hlt => absurd (not_le.1 hlt) (not_lt.2 (hbad i i' hne heq))
      refine ⟨fun ζ => ζ ^ (∑ i, e i - D * (D - 1) / 2) * (∏ i, w i ^ (e i)) *
        (Matrix.of fun i j => V i (e i) ζ j).det, ?_, fun ζ _ => ?_⟩
      · refine ((((differentiableOn_id.pow _).mul (differentiableOn_const _))).mul ?_)
        refine diffOn_det (fun i j ζ => V i (e i) ζ j) fun i j => ?_
        by_cases hlt : e i < D
        · simp only [hV, hlt, ↓reduceIte]
          exact differentiableOn_const _
        · simp only [hV, hlt, ↓reduceIte]
          exact (hρ j).comp (hdiffK i) (hmap · · i)
      · have hp : (∏ i, (ζ * w i) ^ (e i)) = ζ ^ (∑ i, e i) * ∏ i, w i ^ (e i) := by
          simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        rw [hp, ← Nat.add_sub_cancel' hge, pow_add]
        simp only [Nat.add_sub_cancel' hge]
        ring
  choose h hdiff heq using hterm
  refine ⟨fun ζ => ∑ e ∈ Fintype.piFinset (fun _ : ι => Finset.range (D + 1)), h e ζ,
    DifferentiableOn.fun_sum fun e _ => hdiff e, fun ζ hζ => ?_⟩
  rw [hdet ζ hζ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => heq e ζ hζ

/-- **Schwarz lemma for interpolation determinants.** If the `D` functions `f k` are holomorphic
on `D(x, R)` with `|f k| ≤ M k` there, and the `D` points `p l` lie in `D(x, r)`, `0 < r ≤ R`, then
`|det [f k (p l)]| ≤ (r / R) ^ (D (D - 1) / 2) D! ∏ M k`. -/
theorem curve_schwarz {ι : Type*} [Fintype ι] [DecidableEq ι] {r R : ℝ} (hr0 : 0 < r)
    (hrR : r ≤ R) {x : ℂ} {f : ι → ℂ → ℂ} {M : ι → ℝ} {p : ι → ℂ}
    (hf : ∀ k, DifferentiableOn ℂ (f k) (closedBall x R))
    (hM : ∀ k, ∀ u ∈ closedBall x R, ‖f k u‖ ≤ M k)
    (hp : ∀ l, p l ∈ closedBall x r) :
    ‖(Matrix.of fun l k => f k (p l)).det‖ ≤
      (r / R) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) *
        ((Fintype.card ι).factorial * ∏ k, M k) := by
  obtain ⟨g, hg, hfac⟩ := factor_det f x hr0 hrR hf p hp
  set q : ℝ := R / r with hq
  have hq1 : 1 ≤ q := (one_le_div hr0).2 hrR
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  set E := Fintype.card ι * (Fintype.card ι - 1) / 2 with hE
  set K : ℝ := (Fintype.card ι).factorial * ∏ k, M k with hK
  have hsphere : ∀ ζ ∈ sphere (0 : ℂ) q, ‖g ζ‖ ≤ K / q ^ E := by
    intro ζ hζ
    have hζq : ‖ζ‖ = q := by simpa using hζ
    have hin : ∀ l, x + ζ * (p l - x) ∈ closedBall x R := by
      intro l
      have hl : ‖p l - x‖ ≤ r := by simpa [dist_eq_norm] using hp l
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hζq]
      calc q * ‖p l - x‖ ≤ R / r * r := mul_le_mul_of_nonneg_left hl hq0.le
        _ = R := by field_simp
    have hdet : ‖(Matrix.of fun l k => f k (x + ζ * (p l - x))).det‖ ≤ K :=
      norm_det_le_of_col _ M fun l k => hM k _ (hin l)
    rw [hfac ζ (sphere_subset_closedBall hζ), norm_mul, norm_pow, hζq] at hdet
    rw [le_div_iff₀ (pow_pos hq0 E)]
    linarith
  have hclosure : closure (ball (0 : ℂ) q) = closedBall 0 q := closure_ball 0 hq0.ne'
  have hg1 : ‖g 1‖ ≤ K / q ^ E :=
    Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) q) isBounded_ball
      (DifferentiableOn.diffContOnCl (by rw [hclosure]; exact hg))
      (by rw [frontier_ball _ hq0.ne']; exact hsphere)
      (by rw [hclosure]; simpa using hq1)
  have hat1 : (Matrix.of fun l k => f k (x + 1 * (p l - x))).det = 1 ^ E * g 1 :=
    hfac 1 (by simpa using hq1)
  simp only [one_mul, add_sub_cancel] at hat1
  rw [hat1, one_pow, one_mul]
  have hratio : (r / R) ^ E = 1 / q ^ E := by rw [one_div, ← inv_pow, hq, inv_div]
  calc ‖g 1‖ ≤ K / q ^ E := hg1
    _ = (r / R) ^ E * K := by rw [hratio]; ring

end Singmaster.SqrtLog
