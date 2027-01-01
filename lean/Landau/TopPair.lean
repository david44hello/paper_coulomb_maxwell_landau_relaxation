-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TopVariation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem top_pair {n : ℕ} (x w : Gas n) (a : V) :
    (∑ i, inner ℝ a (x i) * inner ℝ a (w i)) ^ 2 ≤ component a x * component a w := by
  unfold component
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => inner ℝ a (x i)) (fun i => inner ℝ a (w i))

end Landau
