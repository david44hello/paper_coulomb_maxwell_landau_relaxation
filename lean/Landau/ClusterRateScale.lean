-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

theorem singular_lower (ha : 0 < α) (ha' : α ≤ 1) (hd : 0 < δ)
    (he : 0 < ε) (he' : ε ≤ δ^2) {v w : V} (h : ‖v-w‖ ≤ 4*δ) :
    (1/17:ℝ) * δ ^ (-α) ≤ singular α ε v w := by
  have hpos : 0 < ‖v-w‖^2 + ε := by positivity
  have hbound : ‖v-w‖^2 + ε ≤ 17 * δ^2 := by
    nlinarith only [he', pow_le_pow_left₀ (norm_nonneg (v-w)) h 2]
  have hc : (1/17 : ℝ) ≤ (17 : ℝ) ^ (-α/2) := by
    calc
      (1/17 : ℝ) = (17 : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, one_div]
      _ ≤ (17 : ℝ) ^ (-α/2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hs : (δ ^ 2) ^ (-α/2) = δ ^ (-α) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hd.le,
      show (2 : ℝ) * (-α/2) = -α by ring]
  unfold singular
  calc
    (1/17 : ℝ) * δ ^ (-α) ≤ (17 : ℝ) ^ (-α/2) * δ ^ (-α) :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hd.le _)
    _ = (17 * δ^2) ^ (-α/2) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 17) (sq_nonneg δ), hs]
    _ ≤ (‖v-w‖^2 + ε) ^ (-α/2) :=
      Real.rpow_le_rpow_of_nonpos hpos hbound (by linarith)

theorem singular_factor (α : ℝ) (he : 0 < ε) (v w : V) :
    (‖v-w‖^2+ε)^((-2-α)/2) = singular α ε v w / (‖v-w‖^2+ε) := by
  have hpos : 0 < ‖v-w‖^2 + ε := by positivity
  unfold singular
  rw [show (-2-α)/2 = -α/2 + (-1) by ring,
    Real.rpow_add hpos, Real.rpow_neg_one, ← div_eq_mul_inv]

end Cluster

end Landau
