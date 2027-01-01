-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockTest

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem window_tail {L δ : ℝ} (hL : 6 ≤ L)
    {z : Parameters} (hz : z ∈ tempWindow δ) (hd : δ ≤ 1/4)
    (x : V) : energyTail L x ≤ 4 * energyTail (L/6) (z.1 + √z.2 • x) := by
  change ‖z.1‖ ≤ δ ∧ |z.2 - 1| ≤ δ at hz
  obtain ⟨hu, ht⟩ := hz
  unfold energyTail
  by_cases hx : L < ‖x‖ ^ 2
  · have htemp : (3 : ℝ) / 4 ≤ z.2 := by
      linarith [(abs_le.mp ht).1]
    have hT : 0 ≤ z.2 := by
      linarith
    have hs : (3 : ℝ) / 4 ≤ √z.2 := by
      by_contra! hsmall
      nlinarith only [htemp, Real.sq_sqrt hT, hsmall,
        mul_le_mul_of_nonneg_right hsmall.le (Real.sqrt_nonneg z.2)]
    have hx1 : 1 ≤ ‖x‖ := by
      by_contra! hsmall
      nlinarith only [hL, hx, hsmall,
        mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg x)]
    have htri := norm_sub_le (z.1 + √z.2 • x) z.1
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)] at htri
    have hnorm : ‖x‖ ≤ 2 * ‖z.1 + √z.2 • x‖ := by
      linarith only [hu, hd, hx1, htri,
        mul_le_mul_of_nonneg_right hs (norm_nonneg x)]
    have hsq : ‖x‖ ^ 2 ≤ 4 * ‖z.1 + √z.2 • x‖ ^ 2 := by
      nlinarith only [pow_le_pow_left₀ (norm_nonneg x) hnorm 2]
    have htail : L / 6 < ‖z.1 + √z.2 • x‖ ^ 2 := by
      linarith only [hL, hx, hsq]
    rw [if_pos hx, if_pos htail]
    exact hsq
  · rw [if_neg hx]
    split
    · exact mul_nonneg (by norm_num) (sq_nonneg _)
    · simp

end Landau
