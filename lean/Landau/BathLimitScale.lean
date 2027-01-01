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

theorem exponent_limit {A B : ℝ} (ha : 0 < A) (hb : β < -γ/2) :
    Tendsto (fun R : ℝ => B*(A*R^2)^β * R^γ) atTop (𝓝 0) := by
  have hneg : 0 < -(2 * β + γ) := by linarith
  have hlim : Tendsto (fun R : ℝ => R ^ (2 * β + γ)) atTop (𝓝 0) := by
    simpa only [neg_neg] using (tendsto_rpow_neg_atTop hneg)
  have h := hlim.const_mul (B * A ^ β)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  change B * A ^ β * R ^ (2 * β + γ) = B * (A * R ^ 2) ^ β * R ^ γ
  rw [Real.rpow_add hR, Real.rpow_mul hR.le, Real.rpow_two,
    Real.mul_rpow ha.le (sq_nonneg R)]
  ring

end Bath

end Landau
