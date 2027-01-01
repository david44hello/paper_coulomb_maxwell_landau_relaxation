-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.EigenInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem scatter_family (n : ℕ) : SymmetricFamily (scatter (n := n)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    unfold scatter
    change ContDiff ℝ 2 (fun x : Gas n =>
      ∑ i, (innerSL ℝ a) (x i) * (innerSL ℝ b) (x i))
    fun_prop
  · intro x a b
    unfold scatter
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  · intro x a
    unfold scatter
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  · intro x a b c
    simp only [scatter, inner_add_left, add_mul, Finset.sum_add_distrib]
  · intro x t a b
    simp only [scatter, real_inner_smul_left, mul_assoc, Finset.mul_sum]

end Landau
