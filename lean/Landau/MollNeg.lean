-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SmoothKernel

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Mollify

scoped instance flatNeg (n : ℕ) : (flatVol n).IsNegInvariant :=
  Measure.IsAddHaarMeasure.isNegInvariant_of_regular (flatVol n)

end Mollify

end Landau
