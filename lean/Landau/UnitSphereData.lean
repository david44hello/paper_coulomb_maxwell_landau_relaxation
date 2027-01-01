-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GeometricGoals

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace UnitSphere

def lift (g : Field 5) := fun x => g (√(21:ℝ) • x)

end UnitSphere

end Landau
