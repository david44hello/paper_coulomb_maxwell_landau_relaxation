-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkLabels

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem mask_decomposition {n : ℕ} (ψ : ℝ → ℝ) (J : Finset (Idx n)) (x : Gas n) :
    maskWeight (fun s => ψ s ^ 2) J x =
      (∏ i ∈ J, (1-ψ (‖x i‖^2)^2)) * slowMask ψ J x ^ 2 := by
  unfold maskWeight slowMask
  rw [← Finset.prod_mul_prod_compl J, ← Finset.prod_pow]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    rw [if_pos hi]
  · apply Finset.prod_congr rfl
    intro i hi
    rw [if_neg (Finset.mem_compl.mp hi)]

end Landau
