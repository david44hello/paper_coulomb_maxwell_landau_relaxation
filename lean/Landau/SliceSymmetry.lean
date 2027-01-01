-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Slicing

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem measurable_affine {n : ℕ} (z : Parameters) :
    Measurable (affine (n := n) z.1 z.2) := by
  apply Continuous.measurable
  unfold affine
  fun_prop

end Landau
