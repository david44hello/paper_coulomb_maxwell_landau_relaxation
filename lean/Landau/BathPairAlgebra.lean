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

theorem pair_growth (hg : -3 ≤ γ) (hg' : γ ≤ 0) (hr : 2 ≤ R)
    {C : ℝ} (hc : 0 < C) :
    4 * (4*fraction R) * (R^(γ+2)*C) ≤ 16*C * R^γ := by
  have hR : 0 < R := by linarith
  have hfrac : fraction R ≤ (R^2)⁻¹ := (fraction_bounds hr).2.2.1
  have hprod : fraction R * R^2 ≤ 1 := by
    calc
      fraction R * R^2 ≤ (R^2)⁻¹ * R^2 :=
        mul_le_mul_of_nonneg_right hfrac (sq_nonneg R)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  rw [Real.rpow_add hR, Real.rpow_two]
  calc
    4 * (4*fraction R) * (R^γ * R^2 * C) =
        (fraction R * R^2) * (16*C * R^γ) := by ring
    _ ≤ 1 * (16*C * R^γ) :=
      mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = 16*C * R^γ := one_mul _

end Bath

end Landau
