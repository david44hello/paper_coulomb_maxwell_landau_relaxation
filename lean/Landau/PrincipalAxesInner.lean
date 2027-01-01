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

private lemma scalar_inner (a b : ℝ) : inner ℝ a b = b * a := by
  calc
    inner ℝ a b = inner ℝ (a • (1 : ℝ)) (b • (1 : ℝ)) := by
      simp only [smul_eq_mul, mul_one]
    _ = b * a := by
      rw [real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
      simp [mul_comm]

theorem gram_row (x : Gas n) (u v : V) :
    inner ℝ u (gram x v) = inner ℝ (spatialRow x u) (spatialRow x v) ∧
    inner ℝ (gram x u) v = inner ℝ u (gram x v) := by
  unfold gram
  constructor
  · rw [inner_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl ?_
    intro i _
    change inner ℝ u (inner ℝ v (x i) • x i) =
      inner ℝ (inner ℝ u (x i)) (inner ℝ v (x i))
    rw [real_inner_smul_right, scalar_inner] <;> ring
  · rw [sum_inner, inner_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    have h : inner ℝ (x i) v = inner ℝ v (x i) := real_inner_comm _ _
    rw [real_inner_smul_left, real_inner_smul_right, h] <;> ring

end PrincipalAxes

end Landau
