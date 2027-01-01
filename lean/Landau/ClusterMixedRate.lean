-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterRateScale
public import Landau.ClusterCross

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

private lemma mixed_cross_le (z d : V) :
    ‖cross z d‖^2 ≤ ‖z‖^2 * ‖d‖^2 := by
  rw [(pair_cross_bounds z d).1]
  calc
    _ = ‖z‖^2 * ‖d‖^2 -
        ((‖z‖^2 + ‖d‖^2 - ‖z-d‖^2) / 2)^2 := by ring
    _ ≤ ‖z‖^2 * ‖d‖^2 := sub_le_self _ (sq_nonneg _)

private lemma mixed_sub_sq_le (a b : V) :
    ‖a-b‖^2 ≤ 2 * (‖a‖^2 + ‖b‖^2) := by
  calc
    ‖a-b‖^2 ≤ (‖a‖ + ‖b‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2
    _ = 2 * (‖a‖^2 + ‖b‖^2) - (‖a‖ - ‖b‖)^2 := by ring
    _ ≤ 2 * (‖a‖^2 + ‖b‖^2) := sub_le_self _ (sq_nonneg _)

theorem pair_rate_point {v w a b : V} (ha : 0 < α) (he : 0 < ε) :
    (‖v-w‖^2+ε)^((-2-α)/2) * ‖cross (v-w) (a-b)‖^2 ≤
      2 * singular α ε v w * (‖a‖^2+‖b‖^2) := by
  have hden : 0 < ‖v-w‖^2 + ε := by positivity
  have hs : 0 ≤ singular α ε v w := by
    unfold singular
    exact Real.rpow_nonneg hden.le _
  have hcross : ‖cross (v-w) (a-b)‖^2 ≤
      (‖v-w‖^2 + ε) * (2 * (‖a‖^2 + ‖b‖^2)) := by
    exact (mixed_cross_le (v-w) (a-b)).trans
      (mul_le_mul (le_add_of_nonneg_right he.le)
        (mixed_sub_sq_le a b) (sq_nonneg _) hden.le)
  rw [singular_factor α he v w]
  calc
    _ ≤ singular α ε v w / (‖v-w‖^2 + ε) *
        ((‖v-w‖^2 + ε) * (2 * (‖a‖^2 + ‖b‖^2))) :=
      mul_le_mul_of_nonneg_left hcross (div_nonneg hs hden.le)
    _ = 2 * singular α ε v w * (‖a‖^2 + ‖b‖^2) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hden.ne']
      ring

end Cluster

end Landau
