-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.StrongTime
public import Landau.SequentialLSC
public import Landau.RegularOrder
public import Landau.FlowTransfer
public import Landau.L1Approx
public import Landau.ApproxDensity
public import Landau.FormLimit
public import Landau.LimitUniqueness
public import Landau.SymmetricLaw

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem measurable_rate (n : ℕ) : rateMeasurable n := by
  intro Q S hs F hd hf
  apply sequential_lsc_measurable
  intro t g hg
  have h (s : ℝ) := propagated_density hs hd (le_max_right s (0:ℝ))
  exact generated_rate_lsc hs (F := fun k => S (max (g k) 0) F)
    (fun k => h (g k)) (h t) ((strong_time hs hf t).comp hg)

end Landau
