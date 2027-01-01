-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

theorem weighted_outer (h2 : Integrable (fun v => ‖v‖^2 * gas (1/2) v) volume)
    (h4 : Integrable (fun v => ‖v‖^4 * gas (1/2) v) volume) {C : ℝ} (hc : 0 < C) :
    let U := fun w => gas (1/2) w * (C+2*‖w‖^2) * ‖w‖^2
    Integrable U volume ∧ (∀ w, 0 ≤ U w) := by
  intro U
  constructor
  · have heq : U = fun w : V =>
        C * (‖w‖^2 * gas (1/2) w) + 2 * (‖w‖^4 * gas (1/2) w) := by
      funext w
      dsimp only [U]
      ring
    rw [heq]
    exact (h2.const_mul C).add (h4.const_mul (2 : ℝ))
  · intro w
    dsimp only [U, gas, maxwellian]
    positivity

end Bath

end Landau
