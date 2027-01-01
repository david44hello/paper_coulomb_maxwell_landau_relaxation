-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockTest

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem window_area {n : ℕ} (hn : NormalCoordinates) (δ : ℝ)
    {A : Set (Gas n)} (ha : MeasurableSet A) :
    (sampleLaw n maxwellian).real (eventAt n δ A) =
      (statsLaw n maxwellian).real (tempWindow δ) * (πN n).real A := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hw : MeasurableSet (tempWindow δ) := by
    have h₁ : IsClosed {z : Parameters | ‖z.1‖ ≤ δ} :=
      isClosed_le continuous_fst.norm continuous_const
    have h₂ : IsClosed {z : Parameters | |z.2 - 1| ≤ δ} :=
      isClosed_le (continuous_snd.sub continuous_const).abs continuous_const
    exact (h₁.inter h₂).measurableSet
  have hp := hn n
  have hrect : MeasurableSet (tempWindow δ ×ˢ A) := hw.prod ha
  have harea : (sampleLaw n maxwellian) (eventAt n δ A) =
      (statsLaw n maxwellian) (tempWindow δ) * (πN n) A := by
    change (sampleLaw n maxwellian)
      ((fun v : Gas n => (sampleStats v, gasRadial v)) ⁻¹' (tempWindow δ ×ˢ A)) = _
    rw [← Measure.map_apply hp.measurable hrect, hp.map_eq, Measure.prod_prod]
  unfold Measure.real
  rw [harea, ENNReal.toReal_mul]

end Landau
