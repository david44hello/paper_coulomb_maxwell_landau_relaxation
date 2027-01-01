-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SquareFields

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem coeff_cost {n : ℕ} (γ : ℝ) {ε : ℝ} (he : 0 < ε) (g : Flux n) :
    ENNReal.ofReal (2 / (Count n * (Count n-1))) * squareCost (softCoeff γ ε) g =
    regularCost γ ε g := by
  have hpow (v : V) :
      ENNReal.ofReal ((‖v‖ ^ 2 + ε) ^ (γ / 2)) =
        (ENNReal.ofReal (‖v‖ ^ 2 + ε)) ^ (γ / 2) := by
    symm
    apply ENNReal.ofReal_rpow_of_pos
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) he
  simp only [squareCost, softCoeff, regularCost, hpow]

end Landau
