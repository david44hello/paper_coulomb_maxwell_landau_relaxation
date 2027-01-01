-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.DualityDefs
public import Landau.WindowMean

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Duality

variable {f a b : V → ℝ} {K L ε r : ℝ} {μ ν : Measure V}

theorem approx_mass (hf : Normalized f) (n : ℕ)
    (hm : Measurable (logTest f n))
    (hb : ∀ v, 0 ≤ f v →
      maxwellian v * exp (logTest f n v) ≤ f v + exp (-(n:ℝ)) * maxwellian v) :
    (∫ v, exp (logTest f n v) ∂lawV maxwellian) ≤ 1 + exp (-(n:ℝ)) := by
  have hM : Density volume maxwellian := nontrivial_gaussian.1.density
  have hfi : Integrable f volume := density_integrable hf.density
  have hMi : Integrable maxwellian volume := density_integrable hM
  have hscaled : Integrable (fun v => exp (-(n:ℝ)) * maxwellian v) volume :=
    hMi.const_mul _
  have hdom : Integrable (fun v => f v + exp (-(n:ℝ)) * maxwellian v) volume :=
    hfi.add hscaled
  have hle : ∀ᵐ v ∂(volume : Measure V),
      maxwellian v * exp (logTest f n v) ≤
        f v + exp (-(n:ℝ)) * maxwellian v := by
    filter_upwards [hf.density.nonneg] with v hv
    exact hb v hv
  have hint : Integrable (fun v => maxwellian v * exp (logTest f n v)) volume := by
    refine hdom.mono'
      (hM.meas.mul (Real.continuous_exp.measurable.comp hm)).aestronglyMeasurable ?_
    filter_upwards [hM.nonneg, hle] with v hv h
    rw [Real.norm_of_nonneg (mul_nonneg hv (Real.exp_pos (logTest f n v)).le)]
    exact h
  have hchange : (∫ v, exp (logTest f n v) ∂lawV maxwellian) =
      ∫ v, maxwellian v * exp (logTest f n v) := by
    unfold lawV
    rw [integral_withDensity_eq_integral_toReal_smul]
    · apply integral_congr_ae
      filter_upwards [hM.nonneg] with v hv
      rw [ENNReal.toReal_ofReal hv, smul_eq_mul]
    all_goals
      first
      | exact hM.meas.ennreal_ofReal
      | exact hM.meas.ennreal_ofReal.aemeasurable
      | exact ae_of_all _ (fun _ => by simp)
  calc
    (∫ v, exp (logTest f n v) ∂lawV maxwellian) =
        ∫ v, maxwellian v * exp (logTest f n v) := hchange
    _ ≤ ∫ v, f v + exp (-(n:ℝ)) * maxwellian v :=
      integral_mono_ae hint hdom hle
    _ = 1 + exp (-(n:ℝ)) := by
      rw [integral_add hfi hscaled, integral_const_mul, hf.density.mass,
        hM.mass, mul_one]

end Duality

end Landau
