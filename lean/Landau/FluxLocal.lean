-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem flux_local {n : ℕ} {f : V → ℝ} {z : Parameters}
    (hz : 0 < total n f z) (hx : ∀ᵐ x : Gas n ∂πN n, ∀ i, 0 ≤ f (affineTest z x i)) :
    (fun x => √(unitSlice n f z x)) =ᵐ[πN n]
      (fun x => (√(total n f z))⁻¹ * rootProduct f (affineTest z x)) := by
  filter_upwards [hx] with x h
  change √((∏ i, f (affineTest z x i)) / total n f z) =
    (√(total n f z))⁻¹ * ∏ i, √(f (affineTest z x i))
  have hp : 0 ≤ ∏ i, f (affineTest z x i) :=
    Finset.prod_nonneg fun i _ => h i
  have hs : √(∏ i, f (affineTest z x i)) =
      ∏ i, √(f (affineTest z x i)) := by
    apply Real.sqrt_prod
    intro i _
    exact h i
  rw [Real.sqrt_div hp, hs, div_eq_mul_inv, mul_comm]

end Landau
