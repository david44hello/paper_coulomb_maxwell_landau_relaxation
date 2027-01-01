-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.NLMeasure

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma nl_maxwell_pos (v : V) : 0 < maxwellian v := by
  unfold maxwellian
  positivity

private lemma nl_maxwell_continuous : Continuous maxwellian := by
  unfold maxwellian
  fun_prop

private lemma nl_maxwell_density : Density volume maxwellian := by
  refine ⟨nl_maxwell_continuous.measurable, ?_, maxwell_mass⟩
  exact Eventually.of_forall fun v => (nl_maxwell_pos v).le

private lemma nl_integral_dilate {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : V → F) (t : ℝ) :
    (∫ v : V, f (t • v)) = (|t| ^ 3)⁻¹ • (∫ v : V, f v) := by
  have hd : Module.finrank ℝ V = 3 := by
    simp [V]
  rw [Measure.integral_comp_smul]
  simp [hd, abs_inv, abs_pow, inv_pow, Real.norm_eq_abs]

private lemma nl_dilated_mass (t : ℝ) (ht : 0 < t) :
    (∫ v : V, maxwellian (t • v)) = (t ^ 3)⁻¹ := by
  rw [nl_integral_dilate, maxwell_mass, abs_of_pos ht, smul_eq_mul, mul_one]

private lemma nl_dilated_integrable (t : ℝ) (ht : 0 < t) :
    Integrable (fun v : V => maxwellian (t • v)) := by
  by_contra hn
  have h := nl_dilated_mass t ht
  rw [integral_undef hn] at h
  exact (ne_of_gt (by positivity : 0 < (t ^ 3)⁻¹)) h.symm

private lemma nl_maxwell_tangent (t : ℝ) (v : V) :
    maxwellian v + ((1 - t ^ 2) / 2) * (‖v‖ ^ 2 * maxwellian v) ≤
      maxwellian (t • v) := by
  have harg : -(‖t • v‖ ^ 2 / 2) =
      -(‖v‖ ^ 2 / 2) + ((1 - t ^ 2) / 2) * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have he : maxwellian (t • v) =
      maxwellian v * exp (((1 - t ^ 2) / 2) * ‖v‖ ^ 2) := by
    unfold maxwellian
    rw [harg, Real.exp_add, mul_assoc]
  rw [he]
  calc
    _ = maxwellian v * (((1 - t ^ 2) / 2) * ‖v‖ ^ 2 + 1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp _) (nl_maxwell_pos v).le

private lemma nl_maxwell_energy_integrable :
    Integrable (fun v : V => ‖v‖ ^ 2 * maxwellian v) := by
  refine ((nl_dilated_integrable (1 / 2) (by norm_num)).const_mul
    (4 : ℝ)).mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold maxwellian
    fun_prop
  · filter_upwards with v
    change ‖‖v‖ ^ 2 * maxwellian v‖ ≤ 4 * maxwellian ((1 / 2 : ℝ) • v)
    have hm := (nl_maxwell_pos v).le
    have hp := mul_nonneg (sq_nonneg ‖v‖) hm
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    linarith only [nl_maxwell_tangent (1 / 2) v, hm, hp]

private lemma nl_maxwell_energy_bound (t : ℝ) (ht : 0 < t) :
    1 + ((1 - t ^ 2) / 2) * (∫ v : V, ‖v‖ ^ 2 * maxwellian v) ≤
      (t ^ 3)⁻¹ := by
  have hm := density_integrable nl_maxwell_density
  have he := nl_maxwell_energy_integrable.const_mul ((1 - t ^ 2) / 2)
  calc
    _ = (∫ v : V, maxwellian v +
        ((1 - t ^ 2) / 2) * (‖v‖ ^ 2 * maxwellian v)) := by
      rw [integral_add hm he, maxwell_mass, integral_const_mul]
    _ ≤ (∫ v : V, maxwellian (t • v)) := by
      exact integral_mono (hm.add he) (nl_dilated_integrable t ht)
        (nl_maxwell_tangent t)
    _ = _ := nl_dilated_mass t ht

private lemma nl_maxwell_energy :
    (∫ v : V, ‖v‖ ^ 2 * maxwellian v) = 3 := by
  let E : ℝ := ∫ v : V, ‖v‖ ^ 2 * maxwellian v
  let g : ℝ → ℝ := fun t => (1 + ((1 - t ^ 2) / 2) * E) * t ^ 3
  have hmax : IsLocalMax g 1 := by
    show ∀ᶠ t in 𝓝 (1 : ℝ), g t ≤ g 1
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    have ht' : 0 < t := ht
    have hp : 0 < t ^ 3 := pow_pos ht' _
    change (1 + ((1 - t ^ 2) / 2) * E) * t ^ 3 ≤ g 1
    calc
      _ ≤ (t ^ 3)⁻¹ * t ^ 3 :=
        mul_le_mul_of_nonneg_right (nl_maxwell_energy_bound t ht') hp.le
      _ = 1 := inv_mul_cancel₀ hp.ne'
      _ = g 1 := by simp [g]
  have hi : HasDerivAt (fun t : ℝ => t) 1 1 := hasDerivAt_id _
  have hd := (((((hi.pow 2).const_sub 1).div_const 2).mul_const E).const_add
    1).mul (hi.pow 3)
  have hz := hmax.hasDerivAt_eq_zero hd
  norm_num at hz
  change E = 3
  linarith

private lemma nl_maxwell_first_integrable :
    Integrable (fun v : V => maxwellian v • v) := by
  refine ((density_integrable nl_maxwell_density).add
    nl_maxwell_energy_integrable).mono' ?_ ?_
  · exact (nl_maxwell_continuous.smul continuous_id).aestronglyMeasurable
  · filter_upwards with v
    change ‖maxwellian v • v‖ ≤ maxwellian v + ‖v‖ ^ 2 * maxwellian v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (nl_maxwell_pos v)]
    have h : ‖v‖ ≤ 1 + ‖v‖ ^ 2 := by
      nlinarith [sq_nonneg (‖v‖ - 1)]
    linarith only [mul_le_mul_of_nonneg_left h (nl_maxwell_pos v).le]

private lemma nl_maxwell_momentum :
    (∫ v : V, maxwellian v • v) = 0 := by
  let f : V → V := fun v => maxwellian v • v
  have hneg : ∀ v : V, f ((-1 : ℝ) • v) = -f v := by
    intro v
    simp [f, maxwellian]
  have hsymm : (∫ v : V, f ((-1 : ℝ) • v)) = ∫ v : V, f v := by
    rw [nl_integral_dilate]
    norm_num
  simp only [hneg, integral_neg] at hsymm
  have hzero : (2 : ℝ) • (∫ v : V, f v) = 0 := by
    rw [two_smul]
    simpa only [hsymm] using neg_add_cancel (∫ v : V, f v)
  change (∫ v : V, f v) = 0
  exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)

private lemma nl_maxwell_relative_zero :
    (fun v : V => maxwellian v * log (maxwellian v / maxwellian v)) =
      fun _ : V => (0 : ℝ) := by
  funext v
  rw [div_self (nl_maxwell_pos v).ne', Real.log_one, mul_zero]

theorem nontrivial_gaussian : Normalized maxwellian ∧ relativeH maxwellian = 0 := by
  refine ⟨⟨nl_maxwell_density, nl_maxwell_first_integrable,
    nl_maxwell_momentum, nl_maxwell_energy, ?_⟩, ?_⟩
  · rw [nl_maxwell_relative_zero]
    simp
  · unfold relativeH
    rw [nl_maxwell_relative_zero]
    simp

end Landau
