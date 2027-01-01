-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockTest

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem window_meas {n : ℕ} {a : V → ℝ} (hm : Measurable a)
    (r L δ : ℝ) : MeasurableSet (tempWindow δ) ∧ MeasurableSet (testSet n a r) ∧
      MeasurableSet (goodTest n a r L) ∧ MeasurableSet (eventAt n δ (goodTest n a r L)) := by
  have hw : MeasurableSet (tempWindow δ) := by
    change MeasurableSet ({z : Parameters | ‖z.1‖ ≤ δ} ∩
      {z : Parameters | |z.2 - 1| ≤ δ})
    apply MeasurableSet.inter
    · apply measurableSet_le <;> fun_prop
    · apply measurableSet_le <;> fun_prop
  have ht : MeasurableSet (testSet n a r) := by
    unfold testSet empirical
    apply measurableSet_le
    · exact measurable_const
    · fun_prop
  have he : Measurable (energyTail L) := by
    unfold energyTail
    apply Measurable.ite
    · apply measurableSet_lt <;> fun_prop
    · fun_prop
    · exact measurable_const
  have hb : MeasurableSet (bad n L) := by
    change MeasurableSet {x : Gas n | 3 / 2 * Count n < ∑ i, energyTail L (x i)}
    apply measurableSet_lt
    · exact measurable_const
    · fun_prop
  have hg : MeasurableSet (goodTest n a r L) := by
    unfold goodTest
    exact ht.diff hb
  have hr : Measurable (gasRadial (n := n)) := by
    unfold gasRadial energy center
    fun_prop
  refine ⟨hw, ht, hg, ?_⟩
  change MeasurableSet (sampleStats ⁻¹' tempWindow δ ∩
    gasRadial ⁻¹' goodTest n a r L)
  exact (hw.preimage (stats_measurable n)).inter (hg.preimage hr)

end Landau
