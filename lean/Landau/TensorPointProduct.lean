-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Tensor

variable {n : ℕ} {f : V → ℝ} {g : V → V} {R : ℝ} {φ : Field n}

theorem line_product (f : V → ℝ) (g : V → V) (x : Gas n) (i : Idx n) (t : V) :
    let B := ∏ j ∈ Finset.univ.erase i, √(f (x j))
    rootProduct f (Function.update x i t) = B * √(f t) ∧
    ∀ j, gradProduct f g (Function.update x i t) i j = B * (g t j) := by
  have hprod :
      (∏ j ∈ Finset.univ.erase i, √(f (Function.update x i t j))) =
        ∏ j ∈ Finset.univ.erase i, √(f (x j)) := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  constructor
  · unfold rootProduct
    rw [← Finset.prod_erase_mul Finset.univ
      (fun j => √(f (Function.update x i t j))) (Finset.mem_univ i),
      hprod, Function.update_self]
  · intro j
    unfold gradProduct
    rw [hprod, Function.update_self] <;> rfl

end Tensor

end Landau
