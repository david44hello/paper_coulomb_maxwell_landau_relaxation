-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.WindowBorel
public import Landau.NLNormalize

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem window_typical (ll : SampleLLN) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1/2 ≤ (statsLaw n maxwellian).real (tempWindow δ) := by
  have hm : MeasurableSet (tempWindow δ) :=
    (window_meas (n := 0) (a := fun _ : V => (0 : ℝ))
      measurable_const 0 0 δ).1
  letI : IsProbabilityMeasure (lawV maxwellian) :=
    law_probability nontrivial_gaussian.1
  have hz : Integrable (fun _ : V => (0 : ℝ)) (lawV maxwellian) :=
    integrable_const 0
  have hlim := ll maxwellian nontrivial_gaussian.1
    (fun _ : V => (0 : ℝ)) (fun _ : V => (0 : ℝ))
    hz hz δ hd (-1) 1 (by norm_num) (by norm_num)
  have hhalf : ∀ᶠ x : ℝ in 𝓝 1, 1 / 2 < x :=
    Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1)
  filter_upwards [hlim.eventually hhalf] with n hn
  rw [statsLaw, Measure.real, Measure.map_apply (stats_measurable n) hm]
  simpa [Measure.real, Set.preimage, empirical] using (le_of_lt hn)

end Landau
