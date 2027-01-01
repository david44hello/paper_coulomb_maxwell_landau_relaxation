-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Shell

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

abbrev Parameters := V × ℝ
abbrev lawV (f : V → ℝ) : Measure V :=
  volume.withDensity (fun v => ENNReal.ofReal (f v))

def sampleStats {n : ℕ} (x : Gas n) : Parameters :=
  ((Count n)⁻¹ • ∑ i, x i, energy (center x) / (3*Count n))

def sampleLaw (n : ℕ) (f : V → ℝ) :=
  Measure.pi (fun _ : Idx n => lawV f)

def statsLaw (n : ℕ) (f : V → ℝ) : Measure Parameters :=
  (sampleLaw n f).map sampleStats

end Landau
