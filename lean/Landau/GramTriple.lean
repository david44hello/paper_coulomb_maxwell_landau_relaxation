-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Frame

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem gram_three {n : ℕ} (x y : Fin 3 → Row n)
    (hx : ∀ k, ∑ i, x k i = 0) (hy : ∀ k, ∑ i, y k i = 0)
    (hg : ∀ a b, inner ℝ (x a) (x b) = inner ℝ (y a) (y b))
    (matchOne : ∀ u v : Row n, (∑ i, u i = 0) → (∑ i, v i = 0) → ‖u‖ = ‖v‖ →
      ∃ U : Row n ≃ₗᵢ[ℝ] Row n, (∀ z, (∑ i, U z i) = ∑ i, z i) ∧ U u = v ∧
      ∀ z, inner ℝ u z = inner ℝ v z → U z = z) :
    ∃ U : Row n ≃ₗᵢ[ℝ] Row n, (∀ z, (∑ i, U z i) = ∑ i, z i) ∧
      ∀ k, U (x k) = y k := by
  have hnorm (k : Fin 3) : ‖x k‖ = ‖y k‖ := by
    have h := hg k k
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h
  have extendMatch (U : Row n ≃ₗᵢ[ℝ] Row n)
      (hs : ∀ z, (∑ i, U z i) = ∑ i, z i) (k : Fin 3) :
      ∃ W : Row n ≃ₗᵢ[ℝ] Row n, (∀ z, (∑ i, W z i) = ∑ i, z i) ∧
        W (x k) = y k ∧ ∀ j, U (x j) = y j → W (x j) = y j := by
    obtain ⟨T, ht, hk, hfix⟩ := matchOne (U (x k)) (y k)
      ((hs (x k)).trans (hx k)) (hy k) ((U.norm_map (x k)).trans (hnorm k))
    refine ⟨U.trans T, fun z => (ht (U z)).trans (hs z), hk, ?_⟩
    intro j hj
    change T (U (x j)) = y j
    rw [hj]
    apply hfix
    calc
      inner ℝ (U (x k)) (y j) = inner ℝ (U (x k)) (U (x j)) := by rw [hj]
      _ = inner ℝ (x k) (x j) := U.inner_map_map _ _
      _ = inner ℝ (y k) (y j) := hg k j
  obtain ⟨U₀, hs₀, h₀, _⟩ :=
    matchOne (x 0) (y 0) (hx 0) (hy 0) (hnorm 0)
  obtain ⟨U₁, hs₁, h₁, hkeep₁⟩ := extendMatch U₀ hs₀ 1
  obtain ⟨U₂, hs₂, h₂, hkeep₂⟩ := extendMatch U₁ hs₁ 2
  refine ⟨U₂, hs₂, ?_⟩
  intro k
  fin_cases k
  · exact hkeep₂ 0 (hkeep₁ 0 h₀)
  · exact hkeep₂ 1 h₁
  · exact h₂

end Landau
