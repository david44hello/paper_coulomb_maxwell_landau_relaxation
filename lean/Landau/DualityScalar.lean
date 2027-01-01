-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.DualityDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Duality

variable {f a b : V → ℝ} {K L ε r : ℝ} {μ ν : Measure V}

theorem exp_slope {x y : ℝ} (hx : |x| ≤ K) (hy : |y| ≤ K) :
    |exp x - exp y| ≤ exp K * |x-y| := by
  have upper (u v : ℝ) (hu : |u| ≤ K) :
      exp u - exp v ≤ exp K * |u - v| := by
    have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v - u))
      (Real.exp_pos u).le
    rw [← Real.exp_add, show u + (v - u) = v by ring] at ht
    calc
      exp u - exp v ≤ exp u * (u - v) := by linarith only [ht]
      _ ≤ exp u * |u - v| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos u).le
      _ ≤ exp K * |u - v| :=
        mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr ((le_abs_self u).trans hu)) (abs_nonneg _)
  refine abs_le.mpr ⟨?_, upper x y hx⟩
  have h := upper y x hy
  rw [abs_sub_comm y x] at h
  linarith only [h]

end Duality

end Landau
