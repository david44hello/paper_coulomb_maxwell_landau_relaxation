-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathDefs
public import Landau.ClusterCross

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

theorem angular_weight {v w : V} (hγ : -3 ≤ γ) (hg : γ ≤ 0) :
    pairWeight γ (v-w) * ENNReal.ofReal (‖cross v w‖^2) ≤ ENNReal.ofReal (weight γ v w) := by
  have hc := (Cluster.pair_cross_bounds v w).2
  by_cases h : v = w
  · subst w
    have hz : ‖cross v v‖ ^ 2 ≤ 0 := by
      simpa using hc
    rw [ENNReal.ofReal_of_nonpos hz, mul_zero]
    exact bot_le
  have hd : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hp : (‖v - w‖ ^ 2) ^ (γ / 2) = ‖v - w‖ ^ γ := by
    rw [← Real.rpow_two ‖v - w‖, ← Real.rpow_mul hd.le,
      show (2 : ℝ) * (γ / 2) = γ by ring]
  have hw : pairWeight γ (v - w) =
      ENNReal.ofReal ((‖v - w‖ ^ 2) ^ (γ / 2)) := by
    unfold pairWeight
    exact ENNReal.ofReal_rpow_of_pos (pow_pos hd 2)
  rw [hw, hp, ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le γ)]
  apply ENNReal.ofReal_le_ofReal
  unfold weight
  rw [Real.rpow_add hd, Real.rpow_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hd.le γ)

end Bath

end Landau
