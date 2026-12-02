/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.ZeroEstimate.Geometry
import Singmaster.SqrtLog.ZeroEstimate.JensenStep
import Singmaster.SqrtLog.ZeroEstimate.ExpPolynomial

/-!
# Assembly of the zero estimate (W Proposition 6.1)

`zeroEstimate_of`: `ZeroEstimateStatement` follows from the components of `ZeroEstimate.Defs`.
The proof is the one of W p. 9-11: the polynomials `Q_j` (`AlgebraQStatement`), the rescaled
function `G(s) = ∑ q_j(s) e^{jTs} K(s)^j`, its truncation `G₀` (`core_step`), near-zeros of `G`
at the rescaled points `s_z` (`near_zero_alg`), Lagrange interpolation and Jensen's formula
(`jensen_step`).
-/

namespace Singmaster.SqrtLog

open Metric Polynomial

theorem zeroEstimate_of (h51 : Lemma51Statement) (hTay : TaylorTruncStatement)
    (hExp : ExpSubOneStatement) (hAlg : AlgebraQStatement) (hJen : JensenCountStatement)
    (hLag : LagrangeBoundStatement) (hP : NumParamStatement) (hCb : NumCbStatement)
    (hF : NumFinalStatement) (hJ : NumJensenStatement) (hA0 : NumA0Statement) :
    ZeroEstimateStatement := by
  intro k d L x₀ η δ κ F A Z hk hL hx₀ hη hT hd hkη hκ hκη hκ0 hFeq hAd hAne hδ0 hδ5 hZb hZs hZw
  by_contra hcon
  have hcon := not_le.1 hcon
  set T : ℝ := zeroT k L x₀ with hTdef
  have ha : (280 : ℝ) ≤ a0 k := hA0 k hk
  have hxpos : 0 < x₀ := by linarith
  have hTpos : 0 < T := by
    have : (0 : ℝ) < 10 * ((k : ℝ) + 1) ^ 2 := by positivity
    linarith
  -- scaling
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = 1 / (a0 k * x₀) := ⟨_, rfl⟩
  have hhpos : 0 < h := by rw [hhdef]; positivity
  have hTh : T = L * h := by rw [hTdef, zeroT, hhdef]; ring
  have hha : h * a0 k = x₀⁻¹ := by rw [hhdef]; field_simp
  have hhc : (h : ℂ) ≠ 0 := by exact_mod_cast hhpos.ne'
  set u₀ : ℂ := (x₀ : ℂ)⁻¹ with hu₀
  set u : ℂ → ℂ := fun s => (h : ℂ) * s + u₀ with hudef
  have hu_diff : Differentiable ℂ u := by fun_prop
  have hu_cont : Continuous u := hu_diff.continuous
  have hu_mem : ∀ s ∈ closedBall (0 : ℂ) (a0 k / 2), u s ∈ closedBall u₀ (x₀⁻¹ / 2) := by
    intro s hs
    rw [mem_closedBall, dist_zero_right] at hs
    rw [mem_closedBall, dist_eq_norm]
    have : u s - u₀ = (h : ℂ) * s := by simp [hudef]
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg hhpos.le, ← hha]
    nlinarith
  -- the polynomials Q_j and the rescaled q_j
  obtain ⟨Q, hQdeg, hQne, hQid⟩ := hAlg k d A hAd hAne
  obtain ⟨J, hJdef⟩ : ∃ J : ℕ, J = ⌈2 * T⌉₊ := ⟨_, rfl⟩
  have hJ1 : 2 * T ≤ J := by rw [hJdef]; exact Nat.le_ceil _
  have hJ2 : (J : ℝ) ≤ 2 * T + 1 := by
    rw [hJdef]; exact (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℂ, c₀ = (L : ℂ) * u₀ + κ u₀ := ⟨_, rfl⟩
  set q : Fin (k + 1) → ℂ[X] := fun j =>
    C (Complex.exp (((j : ℕ) : ℂ) * c₀)) * (Q j).comp (C (h : ℂ) * X + C u₀) with hq
  have hq_eval : ∀ j s, (q j).eval s = Complex.exp (((j : ℕ) : ℂ) * c₀) * (Q j).eval (u s) := by
    intro j s
    simp [hq, hudef, Polynomial.eval_comp]
  have hq_deg : ∀ j, (q j).natDegree ≤ d + k := by
    intro j
    calc (q j).natDegree ≤ ((Q j).comp (C (h : ℂ) * X + C u₀)).natDegree :=
          Polynomial.natDegree_C_mul_le _ _
      _ ≤ (Q j).natDegree * (C (h : ℂ) * X + C u₀).natDegree := Polynomial.natDegree_comp_le
      _ ≤ (Q j).natDegree * 1 :=
          Nat.mul_le_mul_left _ (Polynomial.natDegree_linear_le)
      _ ≤ d + k := by simpa using hQdeg j
  have hq_ne : ∃ j, q j ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := hQne
    refine ⟨j₀, fun h0 => hj₀ ?_⟩
    apply Polynomial.funext
    intro v
    have := hq_eval j₀ ((v - u₀) / h)
    rw [h0] at this
    have hu : u ((v - u₀) / h) = v := by simp [hudef]; field_simp; ring
    rw [hu] at this
    simp only [Polynomial.eval_zero] at this ⊢
    exact (mul_eq_zero.1 this.symm).resolve_left (Complex.exp_ne_zero _)
  -- the functions K^j
  set g : Fin (k + 1) → ℂ → ℂ := fun j s =>
    Complex.exp (((j : ℕ) : ℂ) * (κ (u s) - κ u₀)) with hg
  obtain ⟨V, hV, hVsub, hVdiff⟩ := hκ
  have hκu : DifferentiableOn ℂ (fun s => κ (u s)) (closedBall 0 (a0 k / 2)) :=
    hVdiff.comp hu_diff.differentiableOn (fun s hs => hVsub (hu_mem s hs))
  have hg_diff : ∀ j, DifferentiableOn ℂ (g j) (closedBall 0 (a0 k / 2)) := fun j =>
    ((hκu.sub_const _).const_mul _).cexp
  have hg0 : ∀ j, g j 0 = 1 := by intro j; simp [hg, hudef]
  have hgz : ∀ s, g 0 s = 1 := by intro s; simp [hg]
  have hη9 : η ≤ 9 / 100 := by
    have : η ≤ k * η := by nlinarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)]
    linarith
  have hg1 : ∀ j, ∀ s ∈ closedBall (0 : ℂ) (a0 k / 2), ‖g j s - 1‖ ≤ 1 / 10 := by
    intro j s hs
    apply hExp
    rw [norm_mul, Complex.norm_natCast]
    have h1 := hκη (u s) (hu_mem s hs)
    have h2 : ((j : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 j.2
    calc ((j : ℕ) : ℝ) * ‖κ (u s) - κ u₀‖ ≤ k * η :=
          mul_le_mul h2 h1 (norm_nonneg _) (Nat.cast_nonneg _)
      _ ≤ 9 / 100 := hkη
  obtain ⟨G₀, m₀, s₀, hm₀, hs₀, hG₀s₀, hCa, hGG₀, hqb⟩ :=
    core_step h51 hTay hCb hA0 hk hT hd hJ1 hJ2 q hq_deg hq_ne g hg_diff hg0 hgz hg1
  -- the function G
  set G : ℂ → ℂ := fun s => ∑ j, (q j).eval s * Complex.exp (((j : ℕ) : ℂ) * T * s) * g j s
    with hGdef
  have hterm : ∀ (j : Fin (k + 1)) (s : ℂ),
      (q j).eval s * Complex.exp (((j : ℕ) : ℂ) * T * s) * g j s =
        (Q j).eval (u s) * Complex.exp ((L : ℂ) * u s + κ (u s)) ^ (j : ℕ) := by
    intro j s
    have hT' : (T : ℂ) = (L : ℂ) * (h : ℂ) := by rw [hTh]; push_cast; ring
    have hexp : Complex.exp (((j : ℕ) : ℂ) * c₀) * Complex.exp (((j : ℕ) : ℂ) * T * s) *
        Complex.exp (((j : ℕ) : ℂ) * (κ (u s) - κ u₀)) =
        Complex.exp (((j : ℕ) : ℂ) * ((L : ℂ) * u s + κ (u s))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [hc₀, hT']
      simp only [hudef]
      ring
    rw [hq_eval]
    calc Complex.exp (((j : ℕ) : ℂ) * c₀) * (Q j).eval (u s) *
          Complex.exp (((j : ℕ) : ℂ) * T * s) * g j s
        = (Q j).eval (u s) * (Complex.exp (((j : ℕ) : ℂ) * c₀) *
          Complex.exp (((j : ℕ) : ℂ) * T * s) *
          Complex.exp (((j : ℕ) : ℂ) * (κ (u s) - κ u₀))) := by simp only [hg]; ring
      _ = _ := by rw [hexp, Complex.exp_nat_mul]
  have hGeq : ∀ s, G s = ∑ j, (Q j).eval (u s) * Complex.exp ((L : ℂ) * u s + κ (u s)) ^ (j : ℕ) :=
    fun s => Finset.sum_congr rfl fun j _ => hterm j s
  have hGholo : HoloOn G (closedBall 0 4) := by
    refine ⟨u ⁻¹' V, hV.preimage hu_cont, ?_, ?_⟩
    · intro s hs
      have : s ∈ closedBall (0 : ℂ) (a0 k / 2) := by
        rw [mem_closedBall, dist_zero_right] at hs ⊢
        linarith
      exact hVsub (hu_mem s this)
    · have hκ' : DifferentiableOn ℂ (fun s => κ (u s)) (u ⁻¹' V) :=
        hVdiff.comp hu_diff.differentiableOn (fun s hs => hs)
      refine DifferentiableOn.fun_sum fun j _ => ?_
      refine (((Polynomial.differentiable _).differentiableOn.mul ?_).mul ?_)
      · exact (differentiable_const _ |>.mul differentiable_id |>.cexp).differentiableOn
      · exact ((hκ'.sub_const _).const_mul _).cexp
  -- numerical inputs
  obtain ⟨hν1, hν2, hν3, hν4⟩ := hP k d J T hk hT hd hJ1 hJ2
  obtain ⟨N₁, hN₁def⟩ : ∃ N₁ : ℕ, N₁ = ⌊17 * (4 * (k : ℝ) + 3) * T⌋₊ + 1 := ⟨_, rfl⟩
  have hx0 : (0 : ℝ) ≤ 17 * (4 * (k : ℝ) + 3) * T := by positivity
  have hN₁le : (N₁ : ℝ) ≤ 17 * (4 * k + 3) * T + 1 := by
    rw [hN₁def]; push_cast
    linarith [Nat.floor_le hx0]
  have hN₁gt : 17 * (4 * (k : ℝ) + 3) * T < N₁ := by
    rw [hN₁def]; push_cast
    exact Nat.lt_floor_add_one _
  have hNZ : N₁ ≤ Z.card := by
    have : ⌊17 * (4 * (k : ℝ) + 3) * T⌋₊ < Z.card := (Nat.floor_lt hx0).2 hcon
    omega
  obtain ⟨hfin1, hεδ⟩ := hF k d J N₁ L x₀ δ hk hL hx₀ hT hd hJ1 hJ2 hN₁le hδ0 hδ5
  set Cb : ℝ := zeroCb k (zeroNu k d J) (zeroNuMax k d J) T with hCbdef
  set γ₁ : ℝ := (11 / 5) * ((k : ℝ) + 1) * 3 ^ k * (2 * Real.exp 3) * Cb * δ with hγ₁
  have hCb0 : 0 ≤ Cb := by simp only [hCbdef, zeroCb]; positivity
  have hγ₁0 : 0 ≤ γ₁ := by rw [hγ₁]; positivity
  have hfin1' : 4 * (N₁ : ℝ) * γ₁ * x₀ ^ N₁ ≤ 1 := hfin1
  -- geometry of the points of Z
  have hsz : ∀ z : ℂ, u ((z⁻¹ - u₀) / h) = z⁻¹ := by
    intro z; simp only [hudef]; field_simp; ring
  have hsz_norm : ∀ z ∈ Z, ‖(z⁻¹ - u₀) / (h : ℂ)‖ ≤ 1 / 3 := by
    intro z hz
    obtain ⟨-, -, -, -, hdist, -⟩ := geom_pt ha hx₀ (hZb z hz)
    have h3 : 1 / (3 * a0 k * x₀) = h / 3 := by rw [hhdef]; field_simp
    rw [h3] at hdist
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hhpos.le, div_le_iff₀ hhpos]
    linarith
  have hmem1 : ∀ z ∈ Z, z⁻¹ ∈ closedBall u₀ (x₀⁻¹ / 2) := by
    intro z hz
    obtain ⟨-, -, -, -, hdist, -⟩ := geom_pt ha hx₀ (hZb z hz)
    have h3 : 1 / (3 * a0 k * x₀) = h / 3 := by rw [hhdef]; field_simp
    rw [h3] at hdist
    rw [mem_closedBall, dist_eq_norm]
    have : h ≤ x₀⁻¹ := by rw [← hha]; nlinarith
    have : 0 ≤ x₀⁻¹ := by positivity
    linarith
  have hmem2 : ∀ z ∈ Z, z ∈ closedBall (x₀ : ℂ) (x₀ / 2) := by
    intro z hz
    have := hZb z hz
    rw [mem_closedBall] at this ⊢
    refine this.trans ?_
    apply div_le_div_of_nonneg_left hxpos.le (by norm_num) (by linarith)
  -- the near-zeros of G
  have hnear : ∀ z ∈ Z, ‖G ((z⁻¹ - u₀) / h)‖ ≤ m₀ * γ₁ := by
    intro z hz
    obtain ⟨hz0, -, -, hre, -, hinv⟩ := geom_pt ha hx₀ (hZb z hz)
    have hmem := hmem1 z hz
    have hFz : F z = (z⁻¹)⁻¹ * ((1 - z⁻¹) / 2 +
        Complex.exp ((L : ℂ) * z⁻¹ + κ z⁻¹) / Complex.exp 1) := by
      calc F z = F ((z⁻¹)⁻¹) := by rw [inv_inv]
        _ = _ := hFeq z⁻¹ hmem (by rw [inv_inv]; exact hmem2 z hz)
    obtain ⟨w, hw1, hw2⟩ := hZw z hz
    have hκz : ‖κ z⁻¹‖ ≤ 2 := by
      have h1 := hκη z⁻¹ hmem
      have h2 : ‖κ z⁻¹‖ ≤ ‖κ u₀‖ + ‖κ z⁻¹ - κ u₀‖ := by
        calc ‖κ z⁻¹‖ = ‖κ u₀ + (κ z⁻¹ - κ u₀)‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      linarith
    have hEn : Real.exp (-2) ≤ ‖Complex.exp ((L : ℂ) * z⁻¹ + κ z⁻¹)‖ := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.2
      have h1 : (-2 : ℝ) ≤ (κ z⁻¹).re := by
        have := Complex.abs_re_le_norm (κ z⁻¹)
        have := neg_abs_le (κ z⁻¹).re
        linarith
      have h2 : 0 ≤ L * (z⁻¹).re := mul_nonneg hL.le hre
      simp only [Complex.add_re, Complex.re_ofReal_mul]
      linarith
    have key := near_zero_alg (k := k) (d := d) (Q := Q) (A := A) (u := z⁻¹) (w := w)
      (E := Complex.exp ((L : ℂ) * z⁻¹ + κ z⁻¹)) (Fz := F z) (δ := δ) hQid
      (inv_ne_zero hz0) hinv hEn hδ0 hεδ hFz hw2 (by rw [inv_inv]; exact hw1)
    rw [hGeq, hsz z]
    refine key.trans ?_
    have hs : ‖(z⁻¹ - u₀) / (h : ℂ)‖ ≤ 1 / 3 := hsz_norm z hz
    have hsb : (z⁻¹ - u₀) / (h : ℂ) ∈ closedBall (0 : ℂ) (a0 k / 2) := by
      rw [mem_closedBall, dist_zero_right]; linarith
    have hterm_b : ∀ j : Fin (k + 1),
        ‖(Q j).eval z⁻¹ * Complex.exp ((L : ℂ) * z⁻¹ + κ z⁻¹) ^ (j : ℕ)‖ ≤
          11 / 5 * Cb * m₀ := by
      intro j
      have h1 := hterm j ((z⁻¹ - u₀) / h)
      rw [hsz z] at h1
      rw [← h1, norm_mul]
      have h2 := hqb j ((z⁻¹ - u₀) / h) (by linarith)
      have h3 : ‖g j ((z⁻¹ - u₀) / h)‖ ≤ 11 / 10 := by
        have := hg1 j _ hsb
        have h4 : ‖g j ((z⁻¹ - u₀) / h)‖ ≤ ‖(1 : ℂ)‖ + ‖g j ((z⁻¹ - u₀) / h) - 1‖ := by
          calc _ = ‖(1 : ℂ) + (g j ((z⁻¹ - u₀) / h) - 1)‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        simp only [norm_one] at h4
        linarith
      calc _ ≤ (2 * Cb * m₀) * (11 / 10) :=
            mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
        _ = 11 / 5 * Cb * m₀ := by ring
    have hε0 : 0 ≤ 2 * Real.exp 3 * δ := by positivity
    calc ∑ j : Fin (k + 1), ‖(Q j).eval z⁻¹ * Complex.exp ((L : ℂ) * z⁻¹ + κ z⁻¹) ^ (j : ℕ)‖ *
          (3 ^ (j : ℕ) * (2 * Real.exp 3 * δ))
        ≤ ∑ _j : Fin (k + 1), (11 / 5 * Cb * m₀) * (3 ^ k * (2 * Real.exp 3 * δ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj : (3 : ℝ) ^ (j : ℕ) ≤ 3 ^ k :=
            pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.1 j.2)
          exact mul_le_mul (hterm_b j) (mul_le_mul_of_nonneg_right hj hε0)
            (by positivity) (by positivity)
      _ = m₀ * γ₁ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hγ₁]
          push_cast; ring
  -- interpolation and Jensen
  obtain ⟨Z', hZ'sub, hZ'card⟩ := Finset.exists_subset_card_eq hNZ
  obtain ⟨sz, hszdef⟩ : ∃ sz : ℂ → ℂ, sz = fun z => (z⁻¹ - u₀) / (h : ℂ) := ⟨_, rfl⟩
  have hinj : Set.InjOn sz (Z' : Set ℂ) := by
    intro z _ z' _ hzz
    simp only [hszdef] at hzz
    have := (div_left_inj₀ hhc).1 hzz
    have h2 : z⁻¹ = z'⁻¹ := sub_left_injective this
    exact inv_injective h2
  have hScard : (Z'.image sz).card = N₁ := by rw [Finset.card_image_of_injOn hinj, hZ'card]
  have hS1 : ∀ s ∈ Z'.image sz, ‖s‖ ≤ 1 / 3 := by
    intro s hs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs
    simpa [hszdef] using hsz_norm z (hZ'sub hz)
  have hS2 : ∀ s ∈ Z'.image sz, ∀ s' ∈ Z'.image sz, s ≠ s' → 5 / x₀ ≤ ‖s - s'‖ := by
    intro s hs s' hs' hne
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hs'
    have hzz : z ≠ z' := fun h => hne (by rw [h])
    have h1 := hZs z (hZ'sub hz) z' (hZ'sub hz') hzz
    have h2 := geom_sep ha hx₀ (hZb z (hZ'sub hz)) (hZb z' (hZ'sub hz')) h1
    have h3 : sz z - sz z' = (z⁻¹ - z'⁻¹) / (h : ℂ) := by
      simp only [hszdef]; ring
    rw [h3, norm_div, Complex.norm_real, Real.norm_of_nonneg hhpos.le]
    have h4 : ‖z⁻¹ - z'⁻¹‖ / h = ‖z⁻¹ - z'⁻¹‖ * (a0 k * x₀) := by
      rw [hhdef]; field_simp
    rw [h4]; exact h2
  have hS3 : ∀ s ∈ Z'.image sz, ‖G s‖ ≤ m₀ * γ₁ := by
    intro s hs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hs
    simpa [hszdef] using hnear z (hZ'sub hz)
  have hfin : 4 * ((Z'.image sz).card : ℝ) * (m₀ * γ₁) * x₀ ^ (Z'.image sz).card ≤ m₀ := by
    rw [hScard]
    calc 4 * (N₁ : ℝ) * (m₀ * γ₁) * x₀ ^ N₁ = m₀ * (4 * N₁ * γ₁ * x₀ ^ N₁) := by ring
      _ ≤ m₀ * 1 := mul_le_mul_of_nonneg_left hfin1' hm₀.le
      _ = m₀ := mul_one _
  have hjs := jensen_step hJen hLag hGholo hm₀ hs₀ hG₀s₀ hCa hGG₀ hx₀ (mul_nonneg hm₀.le hγ₁0)
    hS1 hS2 hS3 hfin
  rw [hScard] at hjs
  have hνk : (k : ℝ) * T ≤ (zeroNu k d J : ℝ) := by
    linarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hTpos.le]
  have hJ' := hJ k (zeroNu k d J) T (by exact_mod_cast hν4) hνk
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (N₁ : ℝ) * Real.log 2 ≤ 17 * (zeroNu k d J : ℝ) * Real.log 2 := hjs.trans hJ'
  have h2 : (N₁ : ℝ) ≤ 17 * (zeroNu k d J : ℝ) := le_of_mul_le_mul_right h1 hlog2
  linarith

end Singmaster.SqrtLog
