-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.VariationData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Variation
variable {n : ℕ} {x : Gas n} {M : Forms3 n} {e : Frame3} {d : Fin 3 → ℝ}
variable {a b c r s h L : Field n}

theorem squares (e : Frame3) (v : V) :
    (∑ i, inner ℝ (e i) v ^ 2) = ‖v‖ ^ 2 := by
  calc
    (∑ i, inner ℝ (e i) v ^ 2) =
        ∑ i, inner ℝ v (e i) * inner ℝ (e i) v := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [pow_two, real_inner_comm v (e i)]
    _ = inner ℝ v v := e.sum_inner_mul_inner v v
    _ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v

end Variation

end Landau
