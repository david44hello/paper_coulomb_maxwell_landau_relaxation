-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.UnitSphereData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace UnitSphere

theorem projected_scale (x w : Gas 5) :
    projected ((√(21:ℝ))⁻¹ • x) (√(21:ℝ) • w) =
      √(21:ℝ) • tangentPart x w := by
  have hpos : 0 < √(21:ℝ) := by positivity
  have hden : 3 * Count 5 = (√(21:ℝ)) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num [Count]
  have hinner (u v : V) :
      inner ℝ ((√(21:ℝ))⁻¹ • u) (√(21:ℝ) • v) = inner ℝ u v := by
    rw [inner_smul_left, inner_smul_right]
    change (√(21:ℝ))⁻¹ * (√(21:ℝ) * inner ℝ u v) = inner ℝ u v
    rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have hcenter (i : Idx 5) :
      center (√(21:ℝ) • w) i = √(21:ℝ) • center w i := by
    simp only [center, Pi.smul_apply, ← Finset.smul_sum, smul_sub]
    rw [smul_comm (Count 5)⁻¹ (√(21:ℝ))]
  have hcoeff (a : ℝ) :
      a * (√(21:ℝ))⁻¹ = √(21:ℝ) * (a / (3 * Count 5)) := by
    rw [hden]
    field_simp <;> ring
  funext i
  simp only [projected, tangentPart, Pi.smul_apply, hcenter, hinner,
    smul_sub, smul_smul, hcoeff]

end UnitSphere

end Landau
