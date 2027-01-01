-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SampleAxes

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem axes_trace {n : ℕ} {x : Gas n} (A : Axes x) (hx : x ∈ shell n) :
    axisVal x (A.e 0) + axisVal x (A.e 1) + axisVal x (A.e 2) = 3 := by
  have h : energy x = ‖spatialRow x (A.e 0)‖ ^ 2 +
      ‖spatialRow x (A.e 1)‖ ^ 2 + ‖spatialRow x (A.e 2)‖ ^ 2 :=
    spatial_energy x
      ⟨A.e, A.ortho, 3 / 2, 1, 1 / 2, by norm_num, by norm_num, by norm_num⟩
  unfold axisVal
  rw [← add_div, ← add_div]
  exact (div_eq_iff (count_pos n).ne').2 (h.symm.trans hx.1)

end Landau
