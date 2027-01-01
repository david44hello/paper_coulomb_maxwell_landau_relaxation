-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PrincipalAxesDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace PrincipalAxes

variable {n : ℕ} {x : Gas n} {z e : V} {a : ℝ}

set_option maxHeartbeats 800000 in
theorem triple_test {u v w z : V} (h : triple u v w ≠ 0)
    (h1 : inner ℝ z u = 0) (h2 : inner ℝ z v = 0) (h3 : inner ℝ z w = 0) :
    z = 0 := by
  simp [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three] at h1 h2 h3
  have hz0 : z 0 * triple u v w = 0 := by
    unfold triple
    linear_combination
      (v 1 * w 2 - v 2 * w 1) * h1 +
      (u 2 * w 1 - u 1 * w 2) * h2 +
      (u 1 * v 2 - u 2 * v 1) * h3
  have hz1 : z 1 * triple u v w = 0 := by
    unfold triple
    linear_combination
      (v 2 * w 0 - v 0 * w 2) * h1 +
      (u 0 * w 2 - u 2 * w 0) * h2 +
      (u 2 * v 0 - u 0 * v 2) * h3
  have hz2 : z 2 * triple u v w = 0 := by
    unfold triple
    linear_combination
      (v 0 * w 1 - v 1 * w 0) * h1 +
      (u 1 * w 0 - u 0 * w 1) * h2 +
      (u 0 * v 1 - u 1 * v 0) * h3
  ext i
  change z i = 0
  fin_cases i
  · exact (mul_eq_zero.mp hz0).resolve_right h
  · exact (mul_eq_zero.mp hz1).resolve_right h
  · exact (mul_eq_zero.mp hz2).resolve_right h

end PrincipalAxes

end Landau
