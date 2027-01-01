-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.StaticFoundation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- The rescaled bound on any seven-particle block, expressed on its unit
temperature sphere. The scale e is the internal energy of that block. -/
theorem seven_scaled
    (s7 : UnitSphere.Sobolev) (rows : RowPowerSobolev)
    (F : Field 5) (hf : Density (πN 5) F) {e d γ : ℝ} (he : 0 < e) (hd : 0 ≤ d)
    (hp : ENNReal.ofReal ((2*e)^(-(|γ|/2))) * production 0 F ≤ ENNReal.ofReal d) :
    7 * entropy F ≤ ENNReal.ofReal
      (39*d + |γ| * 39/2 * log (2*e+1) + 1860 + 39 * log 2) :=
  scaled_seven (by norm_num) (seven_log s7 rows) F hf he hd hp

end Landau
