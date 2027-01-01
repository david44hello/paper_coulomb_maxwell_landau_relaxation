-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SevenBase
public import Landau.SevenCascade
public import Landau.HardyMass

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- The singular term on the first fiber is controlled by Lemma 2.4
applied to the square root of the density. The resulting constants are
constructive and do not require a net on the unit sphere. -/
theorem seven_proof (pr : Projected) (field : HardyField)
    (sob : SevenSobolev) (rows : RowPowerSobolev) : Seven 39 1860 := by
  have hh := hardy_of_field field
  have hmass : SevenMass := fun _ hf _ hd hcost => hardy_seven hh hf hd hcost
  have hf := seven_fibers (row_step rows)
  exact seven_reduce (by norm_num) (seven_smooth (seven_base sob) hmass hf pr)

end Landau
