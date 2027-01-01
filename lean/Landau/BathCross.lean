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

theorem cross_score (v w : V) (b c x y : ℝ) :
    ‖cross (v-w) (y • ((b*x) • v) - x • ((c*y) • w))‖^2 =
    (b-c)^2 * (x^2*y^2) * ‖cross v w‖^2 := by
  have hcoord (i j : Fin 3) :
      (v i - w i) * (y * (b*x * v j) - x * (c*y * w j)) -
      (v j - w j) * (y * (b*x * v i) - x * (c*y * w i)) =
      ((b-c)*x*y) * (v i * w j - v j * w i) := by
    ring
  have hcross :
      cross (v-w) (y • ((b*x) • v) - x • ((c*y) • w)) =
      ((b-c)*x*y) • cross v w := by
    ext i
    fin_cases i
    · exact hcoord 1 2
    · exact hcoord 2 0
    · exact hcoord 0 1
  rw [hcross, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

end Bath

end Landau
