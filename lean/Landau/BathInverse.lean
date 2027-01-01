-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathDefs
public import Landau.NormalInverse
public import Landau.NLNormalize

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

private lemma inverse_ball_integrable :
    IntegrableOn (fun v : V => ‖v‖⁻¹) (Metric.ball (0 : V) 1)
      (volume : Measure V) := by
  have hm : Measurable (fun v : V => ‖v‖⁻¹) := by
    fun_prop
  have hd : Module.finrank ℝ V = 3 := finrank_euclideanSpace_fin
  have hd1 : 1 ≤ Module.finrank ℝ V := by
    rw [hd]
    norm_num
  have hd2 : (1 : ℝ) < (Module.finrank ℝ V : ℝ) := by
    rw [hd]
    norm_num
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := (1 : ℝ))
    hd1 hd2 (ae_of_all _ fun v => ?_) hm.aestronglyMeasurable
  have hv : 0 ≤ ‖v‖⁻¹ := inv_nonneg.mpr (norm_nonneg v)
  simp only [Real.norm_of_nonneg hv, Real.rpow_neg (norm_nonneg v),
    Real.rpow_one, one_mul, le_refl]

private def inverseNear : V → ℝ :=
  (Metric.ball (0 : V) 1).indicator (fun v : V => ‖v‖⁻¹)

private lemma inverseNear_nonneg (v : V) : 0 ≤ inverseNear v := by
  by_cases hv : v ∈ Metric.ball (0 : V) 1
  · rw [inverseNear, Set.indicator_of_mem hv]
    positivity
  · simp [inverseNear, hv]

private lemma inverseNear_integrable : Integrable inverseNear volume := by
  unfold inverseNear
  rw [integrable_indicator_iff measurableSet_ball]
  exact inverse_ball_integrable

private lemma inverseNear_translate (z : V) :
    Integrable (fun v : V => inverseNear (v - z)) volume ∧
    (∫ v : V, inverseNear (v - z)) = ∫ v : V, inverseNear v := by
  have hp : MeasurePreserving (fun v : V => v - z) volume volume := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure V) (-z))
  have hi : Integrable inverseNear
      (Measure.map (fun v : V => v - z) volume) := by
    rw [hp.map_eq]
    exact inverseNear_integrable
  constructor
  · exact (integrable_map_measure hi.aestronglyMeasurable
      hp.measurable.aemeasurable).mp hi
  · have he := integral_map hp.measurable.aemeasurable
      hi.aestronglyMeasurable
    rw [hp.map_eq] at he
    exact he.symm

private lemma inverse_maxwell_nonneg (v : V) : 0 ≤ maxwellian v := by
  unfold maxwellian
  positivity

private lemma inverse_maxwell_bound (v : V) :
    maxwellian v ≤ (2 * π) ^ (-(3 / 2 : ℝ)) := by
  unfold maxwellian
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

private lemma inverse_pointwise (v z : V) :
    maxwellian v * ‖v - z‖⁻¹ ≤
      maxwellian v + (2 * π) ^ (-(3 / 2 : ℝ)) * inverseNear (v - z) := by
  by_cases hv : v - z ∈ Metric.ball (0 : V) 1
  · rw [inverseNear, Set.indicator_of_mem hv]
    exact (mul_le_mul_of_nonneg_right (inverse_maxwell_bound v)
      (inv_nonneg.mpr (norm_nonneg (v - z)))).trans
        (le_add_of_nonneg_left (inverse_maxwell_nonneg v))
  · rw [inverseNear, Set.indicator_of_notMem hv, mul_zero, add_zero]
    have hn : 1 ≤ ‖v - z‖ := by
      simpa [Metric.mem_ball, dist_zero_right] using hv
    have hi : ‖v - z‖⁻¹ ≤ 1 := by
      simpa only [one_div, inv_one] using
        one_div_le_one_div_of_le zero_lt_one hn
    exact mul_le_of_le_one_right (inverse_maxwell_nonneg v) hi

theorem inverse_integral :
    ∃ C : ℝ, 0 < C ∧ ∀ z : V,
    Integrable (fun v => maxwellian v * ‖v-z‖⁻¹) volume ∧
    (∫ v, maxwellian v * ‖v-z‖⁻¹) ≤ C := by
  let A : ℝ := (2 * π) ^ (-(3 / 2 : ℝ))
  have hA : 0 ≤ A := by
    unfold A
    positivity
  have hm : Integrable maxwellian volume :=
    density_integrable nontrivial_gaussian.1.density
  have hk : 0 ≤ ∫ v : V, inverseNear v :=
    integral_nonneg inverseNear_nonneg
  refine ⟨1 + A * (∫ v : V, inverseNear v),
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hA hk), ?_⟩
  intro z
  obtain ⟨ht, he⟩ := inverseNear_translate z
  have hmajor : Integrable
      (fun v : V => maxwellian v + A * inverseNear (v - z)) volume :=
    hm.add (ht.const_mul A)
  have hmeas : Measurable
      (fun v : V => maxwellian v * ‖v - z‖⁻¹) := by
    unfold maxwellian
    fun_prop
  have hi : Integrable (fun v : V => maxwellian v * ‖v - z‖⁻¹) volume := by
    refine hmajor.mono' hmeas.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (mul_nonneg (inverse_maxwell_nonneg v)
        (inv_nonneg.mpr (norm_nonneg (v - z))))]
      exact inverse_pointwise v z
  refine ⟨hi, ?_⟩
  calc
    (∫ v : V, maxwellian v * ‖v - z‖⁻¹) ≤
        ∫ v : V, maxwellian v + A * inverseNear (v - z) :=
      integral_mono hi hmajor (fun v => inverse_pointwise v z)
    _ = 1 + A * (∫ v : V, inverseNear v) := by
      rw [integral_add hm (ht.const_mul A), maxwell_mass,
        integral_const_mul, he]

end Bath

end Landau
