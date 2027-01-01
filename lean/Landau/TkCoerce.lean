-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.StepData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace TimeStep
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u v : Field n} {h t s : ℝ}
variable {A : ℝ → Field n → ℝ≥0∞} {U : ℝ → Flow n}

theorem distance_congr {f' g' : Field n} (hf : f =ᵐ[πN n] f') (hg : g =ᵐ[πN n] g') :
    distance f g = distance f' g' := by
  unfold distance
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [hf, hg] with x hx hy
  simp only [Pi.sub_apply, hx, hy]

end TimeStep

end Landau
