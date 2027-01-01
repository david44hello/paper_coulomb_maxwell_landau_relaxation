-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SmoothKernel

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff Convolution
open ContinuousLinearMap
namespace Mollify
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem avg_trunc {u : Field n} {G : Gas n → Gas n} {R : ℝ}
    (k : ℕ) {x : Gas n} (hx : x ∈ Metric.ball (0 : Gas n) R) :
    avg k (truncJet R u G) x = avg k (fun y => (u y,G y)) x := by
  have hout : (bump n k).rOut ≤ 1 := by
    change (2 : ℝ) / ((k : ℝ) + 2) ≤ 1
    rw [div_le_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg k)
  change (∫ y, kernel n k y • truncJet R u G (x - y) ∂flatVol n) =
    ∫ y, kernel n k y • (u (x - y), G (x - y)) ∂flatVol n
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : kernel n k y = 0
  · simp only [hy, zero_smul]
  · have hmem : y ∈ Function.support ((bump n k).normed (flatVol n)) := hy
    rw [ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
    have hxy : x - y ∈ Metric.ball (0 : Gas n) (R + 1) := by
      rw [Metric.mem_ball, dist_zero_right] at hx ⊢
      exact lt_of_le_of_lt (norm_sub_le x y) (add_lt_add hx (hmem.trans_le hout))
    simp only [truncJet, Set.indicator_of_mem hxy]

end Mollify

end Landau
