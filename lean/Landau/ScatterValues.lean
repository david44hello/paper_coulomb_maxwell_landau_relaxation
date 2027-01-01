-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.EigenInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem scatter_trace {n : ℕ} (x : Gas n) : trace3 scatter x = energy x := by
  unfold trace3 scatter energy
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl ?_
  intro a _
  have h : inner ℝ (EuclideanSpace.single a 1) (x i) = x i a := by
    change (∑ b : Fin 3, inner ℝ ((Pi.single a (1 : ℝ) : Fin 3 → ℝ) b)
      (x i b)) = x i a
    rw [Finset.sum_eq_single a]
    · simp [Real.inner_apply]
    · intro b _ hba
      rw [Pi.single_eq_of_ne hba, inner_zero_left]
    · simp
  rw [h, pow_two]

theorem scatter_top (n : ℕ) : largest (scatter (n := n)) = topSquare := by
  funext x
  unfold largest topSquare
  refine iSup_congr fun e => ?_
  unfold scatter
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [pow_two, real_inner_comm (x i) e.val]

end Landau
