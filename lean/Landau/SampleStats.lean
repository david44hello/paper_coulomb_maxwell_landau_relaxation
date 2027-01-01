-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Slicing
public import Landau.AffineShell
public import Landau.EntropyBasic
public import Landau.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem law_probability {f : V → ℝ} (hf : Normalized f) :
    IsProbabilityMeasure (lawV f) := by
  refine ⟨?_⟩
  unfold lawV
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (density_integrable hf.density)
      hf.density.nonneg, hf.density.mass, ENNReal.ofReal_one]

theorem stats_measurable (n : ℕ) :
    Measurable (sampleStats (n := n)) := by
  apply Continuous.measurable
  unfold sampleStats energy center
  fun_prop

theorem stats_probability {f : V → ℝ} (hf : Normalized f) (n : ℕ) :
    IsProbabilityMeasure (statsLaw n f) := by
  letI : IsProbabilityMeasure (lawV f) := law_probability hf
  letI : IsProbabilityMeasure (sampleLaw n f) := by
    unfold sampleLaw
    infer_instance
  refine ⟨?_⟩
  unfold statsLaw
  rw [Measure.map_apply (stats_measurable n) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

theorem stats_affine {n : ℕ} {x : Gas n} (hx : x ∈ shell n)
    (u : V) {T : ℝ} (hT : 0 < T) :
    sampleStats (affine u T x) = (u,T) := by
  obtain ⟨hs, he⟩ := affine_shell u hT hx
  have hn : Count n ≠ 0 := by
    unfold Count
    positivity
  have hmean : (Count n)⁻¹ • (∑ i, affine u T x i) = u := by
    rw [hs, smul_smul, inv_mul_cancel₀ hn, one_smul]
  have ht : 3 * Count n ≠ 0 := mul_ne_zero (by norm_num) hn
  unfold sampleStats energy center
  rw [hmean, he, mul_comm (3 * Count n) T, mul_div_cancel_right₀ T ht]

end Landau
