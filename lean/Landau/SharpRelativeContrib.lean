-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

theorem total_row {g : Idx n → Idx n → ℝ} (hs : ∀ i j, g i j = g j i)
    (h0 : ∀ i, g i i = 0) (hf : ∀ i ≠ 0, ∀ j ≠ 0, g i j = 0) :
    (∑ i, ∑ j, g i j) = 2 * ∑ j, g 0 j := by
  have hm : (0 : Idx n) ∈ Finset.univ := Finset.mem_univ _
  have hoff :
      (∑ i ∈ Finset.univ.erase (0 : Idx n), ∑ j, g i j) =
        ∑ i ∈ Finset.univ.erase (0 : Idx n), g 0 i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hz : (∑ j ∈ Finset.univ.erase (0 : Idx n), g i j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      exact hf i (Finset.mem_erase.mp hi).1 j (Finset.mem_erase.mp hj).1
    rw [← Finset.sum_erase_add Finset.univ (g i) hm, hz, zero_add, hs i 0]
  have hrow := Finset.sum_erase_add Finset.univ (g 0) hm
  rw [h0 0, add_zero] at hrow
  rw [← Finset.sum_erase_add Finset.univ (fun i : Idx n => ∑ j, g i j) hm,
    hoff, hrow, two_mul]

end Sharp

end Landau
