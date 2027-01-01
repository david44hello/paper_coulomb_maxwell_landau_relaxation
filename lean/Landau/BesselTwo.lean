-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Frame

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem two_projection {n : ℕ} {u v : Row n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (ho : inner ℝ u v = 0) (z : Row n) :
    inner ℝ u z ^ 2 + inner ℝ v z ^ 2 ≤ ‖z‖ ^ 2 := by
  have h1 : inner ℝ v u = 0 := by rw [real_inner_comm]; exact ho
  have he := sq_nonneg ‖z - inner ℝ u z • u - inner ℝ v z • v‖
  rw [← real_inner_self_eq_norm_sq] at he
  have h2 : inner ℝ z v = inner ℝ v z := real_inner_comm _ _
  have h3 : inner ℝ z u = inner ℝ u z := real_inner_comm _ _
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hu,hv,ho,h1,h2,h3,norm_smul,Real.norm_eq_abs,mul_one,sq_abs] at he
  linarith

end Landau
