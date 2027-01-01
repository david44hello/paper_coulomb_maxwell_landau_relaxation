-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}
open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

theorem single_upper {N r : ℝ} (hn : 6 ≤ N) (hr : 0 ≤ r)
    (hu : r + r/(N-1) < 3*N) :
    (3*(N-1)-5)/2 * log (1 - (r + r/(N-1))/(3*N)) ≤ -r/4 := by
  have hN : 0 < 3 * N := by linarith
  have hdiv : 0 ≤ r / (N - 1) := div_nonneg hr (by linarith)
  let z := (r + r / (N - 1)) / (3 * N)
  have hz : 0 ≤ z := div_nonneg (add_nonneg hr hdiv) hN.le
  have hpos : 0 < 1 - z := sub_pos.mpr ((div_lt_one hN).mpr hu)
  have hlog : log (1 - z) ≤ -z := by
    linarith only [Real.log_le_sub_one_of_pos hpos]
  have hc : 3 * N / 4 ≤ (3 * (N - 1) - 5) / 2 := by
    linarith
  have hcancel : z * (3 * N) = r + r / (N - 1) :=
    div_mul_cancel₀ _ hN.ne'
  calc
    (3 * (N - 1) - 5) / 2 * log (1 - z)
        ≤ (3 * (N - 1) - 5) / 2 * (-z) :=
      mul_le_mul_of_nonneg_left hlog (by linarith)
    _ ≤ 3 * N / 4 * (-z) :=
      mul_le_mul_of_nonpos_right hc (neg_nonpos.mpr hz)
    _ ≤ -r / 4 := by
      linarith only [hcancel, hdiv]

end Cluster

end Landau
