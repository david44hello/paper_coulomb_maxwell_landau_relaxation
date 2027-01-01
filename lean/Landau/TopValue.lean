-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TopVariation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem top_value {n : ℕ} (x : Gas n) :
    1 - topSquare x / (3*Count n) = collinearity x := by
  letI : Nonempty {v : V // ‖v‖ = 1} :=
    ⟨⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩⟩
  let f : {v : V // ‖v‖ = 1} → ℝ :=
    fun e => ∑ i, inner ℝ (x i) e.val ^ 2
  have hc : 0 < Count n := count_pos n
  have hf : BddAbove (Set.range f) := by
    refine ⟨energy x, ?_⟩
    rintro _ ⟨e, rfl⟩
    unfold f energy
    refine Finset.sum_le_sum ?_
    intro i _
    have h' : ‖inner ℝ (x i) e.val‖ ≤ ‖x i‖ * ‖e.val‖ := by
      apply norm_inner_le_norm
    have h : |inner ℝ (x i) e.val| ≤ ‖x i‖ := by
      simpa only [Real.norm_eq_abs, e.property, mul_one] using h'
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hg : BddAbove (Set.range (fun e => f e / Count n)) := by
    refine ⟨(⨆ e, f e) / Count n, ?_⟩
    rintro _ ⟨e, rfl⟩
    exact div_le_div_of_nonneg_right (le_ciSup hf e) hc.le
  have hs : (⨆ e, f e / Count n) = (⨆ e, f e) / Count n := by
    apply le_antisymm
    · refine ciSup_le fun e => ?_
      exact div_le_div_of_nonneg_right (le_ciSup hf e) hc.le
    · apply (div_le_iff₀ hc).2
      refine ciSup_le fun e => ?_
      exact (div_le_iff₀ hc).1 (le_ciSup hg e)
  change 1 - (⨆ e, f e) / (3 * Count n) =
    1 - (⨆ e, f e / Count n) / 3
  rw [hs, div_div, mul_comm (Count n) (3 : ℝ)]

end Landau
