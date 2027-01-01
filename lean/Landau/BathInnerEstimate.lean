-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathMajorant
public import Landau.BathIntegrate
public import Landau.NLNormalize

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

theorem avg_kernel (hγ : -3 ≤ γ) (hg : γ ≤ 0) (hr : 2 ≤ R)
    {C : ℝ} (hc : 0 < C) (hC : ∀ z : V,
      Integrable (fun v => maxwellian v * ‖v-z‖⁻¹) volume ∧
      (∫ v, maxwellian v * ‖v-z‖⁻¹) ≤ C) (w : V) :
    Integrable (fun v => gas R v * ‖v-w‖^(γ+2)) volume ∧
    (∫ v, gas R v * ‖v-w‖^(γ+2)) ≤ R^(γ+2) * (7+C+2*‖w‖^2) := by
  have hR : 0 < R := by linarith
  have hn := nontrivial_gaussian.1
  have hm : Integrable maxwellian volume :=
    density_integrable hn.density
  have he : Integrable (fun v : V => ‖v‖^2 * maxwellian v) volume := by
    by_contra h
    have heq := hn.energy
    rw [integral_undef h] at heq
    norm_num at heq
  have hpos (v : V) : 0 ≤ maxwellian v := by
    unfold maxwellian
    positivity
  obtain ⟨hz, hzle⟩ := hC (R⁻¹ • w)
  let B : V → ℝ := fun v =>
    (1 + 2*‖w‖^2) * maxwellian v +
      2 * (‖v‖^2 * maxwellian v) +
      maxwellian v * ‖v - R⁻¹ • w‖⁻¹
  have h0 : Integrable (fun v : V =>
      (1 + 2*‖w‖^2) * maxwellian v) volume :=
    hm.const_mul _
  have h2 : Integrable (fun v : V =>
      2 * (‖v‖^2 * maxwellian v)) volume :=
    he.const_mul _
  have h02 : Integrable (fun v : V =>
      (1 + 2*‖w‖^2) * maxwellian v +
        2 * (‖v‖^2 * maxwellian v)) volume :=
    h0.add h2
  have hB : Integrable B volume :=
    h02.add hz
  have hBint : (∫ v, B v) ≤ 7 + C + 2*‖w‖^2 := by
    unfold B
    rw [integral_add h02 hz, integral_add h0 h2,
      integral_const_mul, hn.density.mass, integral_const_mul, hn.energy]
    linarith
  have hmajor : Integrable (fun v : V => R^(γ+2) * B v) volume :=
    hB.const_mul _
  have hbound (v : V) :
      maxwellian v * ‖R • v - w‖^(γ+2) ≤ R^(γ+2) * B v := by
    calc
      _ ≤ maxwellian v * (R^(γ+2) *
          (1 + 2*‖v‖^2 + 2*‖w‖^2 + ‖v - R⁻¹ • w‖⁻¹)) :=
        mul_le_mul_of_nonneg_left (scaled_power hγ hg hr v w) (hpos v)
      _ = R^(γ+2) * B v := by
        unfold B
        ring
  have hint : Integrable (fun v : V =>
      maxwellian v * ‖R • v - w‖^(γ+2)) volume := by
    refine hmajor.mono' ?_ ?_
    · have hpow : Measurable (fun v : V => ‖R • v - w‖^(γ+2)) := by
        fun_prop
      exact (hn.density.meas.mul hpow).aestronglyMeasurable
    · filter_upwards with v
      have hv : 0 ≤ maxwellian v * ‖R • v - w‖^(γ+2) :=
        mul_nonneg (hpos v) (Real.rpow_nonneg (norm_nonneg _) _)
      rw [Real.norm_eq_abs, abs_of_nonneg hv]
      exact hbound v
  obtain ⟨hchange, hiff⟩ :=
    gas_change hR (fun v : V => ‖v - w‖^(γ+2))
  refine ⟨hiff.mpr hint, hchange.trans_le ?_⟩
  calc
    (∫ v, maxwellian v * ‖R • v - w‖^(γ+2))
        ≤ ∫ v, R^(γ+2) * B v :=
      integral_mono hint hmajor hbound
    _ ≤ R^(γ+2) * (7 + C + 2*‖w‖^2) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hBint (Real.rpow_nonneg hR.le _)

end Bath

end Landau
