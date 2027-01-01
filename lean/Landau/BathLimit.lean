-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathFraction

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

theorem fraction_limit : Tendsto fraction atTop (𝓝[>] (0:ℝ)) := by
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero
  have hsq : Tendsto (fun x : ℝ => (x^2)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hinv.pow 2
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hsq ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      exact (fraction_bounds hx).1.le
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
      exact (fraction_bounds hx).2.2.1
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    exact (fraction_bounds hx).1

end Bath

end Landau
