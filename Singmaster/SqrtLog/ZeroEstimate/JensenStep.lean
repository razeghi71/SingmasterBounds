/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/
import Singmaster.SqrtLog.ZeroEstimate.Defs

/-!
# The abstract second half of the zero estimate

`jensen_step`: the Jensen argument of W p. 11. Given a function `G` holomorphic near `D(0, 4)`
that is within `m₀ / 2` of an exponential polynomial `G₀` with `|G₀(s₀)| = m₀`, and whose values
at `N` well separated points of `D(0, 1/3)` are small, one gets `N log 2 ≤ log (4 C_a + 3)`.
-/

namespace Singmaster.SqrtLog

open Metric Polynomial

theorem jensen_step (hJen : JensenCountStatement) (hLag : LagrangeBoundStatement)
    {G G₀ : ℂ → ℂ} {m₀ Ca γ x₀ : ℝ} {S : Finset ℂ} {s₀ : ℂ}
    (hG : HoloOn G (closedBall 0 4)) (hm₀ : 0 < m₀) (hs₀ : ‖s₀‖ ≤ 1 / 2)
    (hGs₀ : ‖G₀ s₀‖ = m₀) (hCa : ∀ s : ℂ, ‖s‖ ≤ 5 → ‖G₀ s‖ ≤ Ca * m₀)
    (hGG₀ : ∀ s : ℂ, ‖s‖ ≤ 4 → ‖G s - G₀ s‖ ≤ m₀ / 2) (hx₀ : 1 ≤ x₀) (hγ : 0 ≤ γ)
    (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1 / 3) (hS2 : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 5 / x₀ ≤ ‖s - s'‖)
    (hS3 : ∀ s ∈ S, ‖G s‖ ≤ γ) (hfin : 4 * S.card * γ * x₀ ^ S.card ≤ m₀) :
    (S.card : ℝ) * Real.log 2 ≤ Real.log (4 * Ca + 3) := by
  obtain ⟨P, hP1, hP2⟩ := hLag G S γ x₀ hx₀ hγ hS1 hS2 hS3
  have hP : ∀ s : ℂ, ‖s‖ ≤ 4 → ‖P.eval s‖ ≤ m₀ / 4 := fun s hs => by
    have := hP2 s hs
    linarith
  have hfG : ∀ s : ℂ, ‖s‖ ≤ 4 → ‖(G s - P.eval s) - G₀ s‖ ≤ 3 / 4 * m₀ := fun s hs => by
    have h1 := hGG₀ s hs
    have h2 := hP s hs
    have : (G s - P.eval s) - G₀ s = (G s - G₀ s) - P.eval s := by ring
    rw [this]
    calc ‖(G s - G₀ s) - P.eval s‖ ≤ ‖G s - G₀ s‖ + ‖P.eval s‖ := norm_sub_le _ _
      _ ≤ 3 / 4 * m₀ := by linarith
  have hCa1 : 1 ≤ Ca := by
    have := hCa s₀ (by linarith)
    rw [hGs₀] at this
    by_contra h
    push Not at h
    nlinarith
  have hball : ∀ s : ℂ, s ∈ closedBall s₀ 3 → ‖s‖ ≤ 7 / 2 := fun s hs => by
    rw [mem_closedBall, dist_eq_norm] at hs
    calc ‖s‖ = ‖(s - s₀) + s₀‖ := by ring_nf
      _ ≤ ‖s - s₀‖ + ‖s₀‖ := norm_add_le _ _
      _ ≤ 7 / 2 := by linarith
  have hholo : HoloOn (fun s => G s - P.eval s) (closedBall s₀ 3) := by
    obtain ⟨V, hV, hsub, hdiff⟩ := hG
    refine ⟨V, hV, fun s hs => hsub ?_, hdiff.sub (P.differentiable.differentiableOn)⟩
    rw [mem_closedBall, dist_zero_right]
    linarith [hball s hs]
  have hlow : m₀ / 4 ≤ ‖G s₀ - P.eval s₀‖ := by
    have h1 := hfG s₀ (by linarith)
    have h2 : ‖G₀ s₀‖ ≤ ‖G s₀ - P.eval s₀‖ + ‖(G s₀ - P.eval s₀) - G₀ s₀‖ := by
      calc ‖G₀ s₀‖ = ‖(G s₀ - P.eval s₀) - ((G s₀ - P.eval s₀) - G₀ s₀)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hsph : ∀ z ∈ sphere s₀ 3, ‖G z - P.eval z‖ ≤ (Ca + 3 / 4) * m₀ := fun z hz => by
    have hz' := hball z (sphere_subset_closedBall hz)
    have h1 := hfG z (by linarith)
    have h2 := hCa z (by linarith)
    calc ‖G z - P.eval z‖ ≤ ‖G₀ z‖ + ‖(G z - P.eval z) - G₀ z‖ := by
          calc ‖G z - P.eval z‖ = ‖G₀ z + ((G z - P.eval z) - G₀ z)‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
      _ ≤ (Ca + 3 / 4) * m₀ := by linarith
  have hzero : ∀ z ∈ S, z ∈ closedBall s₀ (3 / 2) ∧ (fun s => G s - P.eval s) z = 0 :=
    fun z hz => by
      refine ⟨?_, by simp only [hP1 z hz, sub_self]⟩
      rw [mem_closedBall, dist_eq_norm]
      calc ‖z - s₀‖ ≤ ‖z‖ + ‖s₀‖ := norm_sub_le _ _
        _ ≤ 3 / 2 := by linarith [hS1 z hz]
  have key := hJen (fun s => G s - P.eval s) s₀ 3 (m₀ / 4) ((Ca + 3 / 4) * m₀) S (by norm_num)
    hholo (by linarith) (by nlinarith) hlow hsph hzero
  have hq : (Ca + 3 / 4) * m₀ / (m₀ / 4) = 4 * Ca + 3 := by
    field_simp
  rwa [hq] at key

end Singmaster.SqrtLog
