-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}
open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

theorem angular_scale_cost {D U W : ℝ} (hd : 0 < δ) (ha : 0 < a)
    (hz : 0 < Z) (hU : 0 < U) (hW : 0 < W)
    (hD : D = 4 * (3*(32/a)^2) * (U+W)) (α : ℝ) :
    2 * (3*(32/(a*δ))^2) * (U*δ^(-α)*Z + U*δ^(-α)*Z) ≤ D*Z*(δ^(-α)/δ^2) ∧
    2 * (3*(32/(a*δ))^2) * (W*Z) ≤ D*Z*(δ^2)⁻¹ := by
  subst D
  have hp : 0 < δ ^ (-α) := Real.rpow_pos_of_pos hd _
  have hu : U * δ ^ (-α) * Z ≤ (U + W) * δ ^ (-α) * Z :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hW.le) hp.le) hz.le
  have hw : W * Z ≤ (U + W) * Z :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hU.le) hz.le
  constructor
  · calc
      _ ≤ 2 * (3*(32/(a*δ))^2) *
          ((U+W)*δ^(-α)*Z + (U+W)*δ^(-α)*Z) :=
        mul_le_mul_of_nonneg_left (add_le_add hu hu) (by positivity)
      _ = _ := by
        field_simp <;> ring
  · calc
      _ ≤ 4 * (3*(32/(a*δ))^2) * ((U+W)*Z) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) (by positivity))
          hw (by positivity) (by positivity)
      _ = _ := by
        field_simp <;> ring

end Cluster

end Landau
