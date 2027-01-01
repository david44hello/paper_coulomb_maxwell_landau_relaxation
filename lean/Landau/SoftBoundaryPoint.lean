-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftTerms
public import Landau.SoftTriple

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

theorem point_bound {u : Field n} {b : ℝ} (hb : 0 < b) (he : 0 < ε)
    (σ Λ : ℝ) (x : Gas n) (i j : Idx n)
    (h : (∑ a, Count n * along (pairDirection i j a) (tested γ ε φ u i j a) x) =
      u x ^ 2 * pairQ γ ε φ (x i) (x j) +
      2 * softCoeff γ ε i j x * u x * (∑ a, rotation u i j x a * pairTest φ (x i) (x j) a)) :
    u x ^ 2 * pairQ γ ε φ (x i) (x j) ≤
      u x ^ 2 * paid γ ε σ Λ b φ (x i) (x j) +
      b * softCoeff γ ε i j x * ‖rotation u i j x‖ ^ 2 + boundary γ ε σ Λ φ u i j x := by
  have hw : 0 ≤ softCoeff γ ε i j x := ((coeff_smooth γ he i j).2 x).le
  by_cases hn : near σ Λ (x i) (x j)
  · have hx : x ∈ closeSet σ Λ i j := hn
    have hy := young_terms (softCoeff γ ε i j x) b hw hb (u x)
      (rotation u i j x) (pairTest φ (x i) (x j))
    simp only [boundary, Set.indicator_of_mem hx, h, paid, farQ, nearQ,
      if_pos hn, zero_add]
    unfold softCoeff at hy ⊢
    linear_combination hy
  · have hx : x ∉ closeSet σ Λ i j := hn
    simp only [boundary, Set.indicator_of_notMem hx, paid, farQ, nearQ,
      if_neg hn, mul_zero, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hb.le hw) (sq_nonneg _))

end Soft

end Landau
