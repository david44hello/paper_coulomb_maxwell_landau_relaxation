-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.HarmonicData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Harmonics
open SphereCalculus
variable {n k j : ℕ} {f g h p u : Field n} {x : Gas n} {a : ℝ}

theorem smooth (hf : Hom n k f) : ContDiff ℝ ∞ f := by
  induction hf with
  | constant c => exact contDiff_const
  | zero m => exact contDiff_const (c := (0 : ℝ))
  | add _ _ ihf ihg => exact ContDiff.add ihf ihg
  | scale c _ ih => exact ContDiff.const_smul c ih
  | step L _ ih => exact ContDiff.mul (ContinuousLinearMap.contDiff L) ih

end Harmonics

end Landau
