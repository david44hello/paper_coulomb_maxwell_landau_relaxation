-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ExpoTail

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma nl_energy_integrable {f : V → ℝ} (hf : Normalized f) :
    Integrable (fun v : V => ‖v‖ ^ 2 * f v) volume := by
  by_contra hi
  have he := hf.energy
  rw [integral_undef hi] at he
  norm_num at he

private lemma nl_tail_set_measurable (s : ℝ) :
    MeasurableSet {v : V | s < ‖v‖ ^ 2} := by
  have hc : Continuous (fun v : V => ‖v‖ ^ 2) := by fun_prop
  exact measurableSet_lt measurable_const hc.measurable

private lemma nl_tailFactor_nonneg (β a : ℝ) :
    0 ≤ tailFactor β a := by
  unfold tailFactor
  exact le_trans zero_le_one (le_max_left _ _)

private lemma nl_exp_tail_point {β a R X : ℝ}
    (hb : 0 < β) (ha : 0 < a) (hR : 0 ≤ R) (hx : 0 ≤ X)
    (ht : R < X ^ 2) :
    X ^ 2 ≤ tailFactor β a * exp (-(a / 2) * R ^ (β / 2)) *
      exp (a * X ^ β) := by
  have hp : R ^ (β / 2) ≤ X ^ β := by
    calc
      R ^ (β / 2) ≤ (X ^ 2) ^ (β / 2) :=
        Real.rpow_le_rpow hR ht.le (by positivity)
      _ = (X ^ (2 : ℝ)) ^ (β / 2) := by rw [Real.rpow_two]
      _ = X ^ ((2 : ℝ) * (β / 2)) := (Real.rpow_mul hx _ _).symm
      _ = X ^ β := by rw [show (2 : ℝ) * (β / 2) = β by ring]
  refine (norm_exp_point hb ha hx).trans ?_
  rw [mul_assoc (tailFactor β a), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (nl_tailFactor_nonneg β a)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hp ha.le]

theorem nl_exp_tail {f : V → ℝ} (hf : Normalized f) {β a : ℝ} (hb : 0 < β) (ha : 0 < a)
    (hm : finiteExp f β a) {L : ℝ} (hL : 0 < L) :
    nlTail f (L/42) ≤ tailFactor β a * exp (-(a/2)*(L/42)^(β/2)) * nlExp f β a := by
  let C : ℝ := tailFactor β a * exp (-(a / 2) * (L / 42) ^ (β / 2))
  have hC : 0 ≤ C :=
    mul_nonneg (nl_tailFactor_nonneg β a) (Real.exp_pos _).le
  unfold finiteExp at hm
  unfold nlTail nlExp
  rw [← integral_indicator (nl_tail_set_measurable (L / 42)),
    ← integral_const_mul]
  refine integral_mono_ae
    ((nl_energy_integrable hf).indicator (nl_tail_set_measurable (L / 42)))
    (hm.const_mul C) ?_
  filter_upwards [hf.density.nonneg] with v hv
  by_cases ht : v ∈ {z : V | L / 42 < ‖z‖ ^ 2}
  · rw [Set.indicator_of_mem ht]
    change L / 42 < ‖v‖ ^ 2 at ht
    change ‖v‖ ^ 2 * f v ≤ C * (exp (a * ‖v‖ ^ β) * f v)
    rw [← mul_assoc C]
    exact mul_le_mul_of_nonneg_right
      (nl_exp_tail_point hb ha (R := L / 42) (by positivity) (norm_nonneg v) ht) hv
  · rw [Set.indicator_of_notMem ht]
    exact mul_nonneg hC (mul_nonneg (Real.exp_pos _).le hv)

theorem nl_exp_lower {f : V → ℝ} (hf : Normalized f) {β a : ℝ} (ha : 0 < a)
    (hm : finiteExp f β a) : 1 ≤ nlExp f β a := by
  unfold finiteExp at hm
  unfold nlExp
  calc
    (1 : ℝ) = (∫ v, f v) := hf.density.mass.symm
    _ ≤ (∫ v, exp (a * ‖v‖ ^ β) * f v) := by
      refine integral_mono_ae (density_integrable hf.density) hm ?_
      filter_upwards [hf.density.nonneg] with v hv
      have he : 1 ≤ exp (a * ‖v‖ ^ β) := by
        rw [← Real.exp_zero, Real.exp_le_exp]
        exact mul_nonneg ha.le (Real.rpow_nonneg (norm_nonneg v) β)
      exact le_mul_of_one_le_left hv he

theorem nl_tail_anti {f : V → ℝ} (hf : Normalized f) {s t : ℝ} (h : s ≤ t) :
    nlTail f t ≤ nlTail f s := by
  unfold nlTail
  rw [← integral_indicator (nl_tail_set_measurable t),
    ← integral_indicator (nl_tail_set_measurable s)]
  have hi := nl_energy_integrable hf
  refine integral_mono_ae (hi.indicator (nl_tail_set_measurable t))
    (hi.indicator (nl_tail_set_measurable s)) ?_
  filter_upwards [hf.density.nonneg] with v hv
  by_cases ht : v ∈ {z : V | t < ‖z‖ ^ 2}
  · have hs : v ∈ {z : V | s < ‖z‖ ^ 2} := lt_of_le_of_lt h ht
    simp only [Set.indicator_of_mem ht, Set.indicator_of_mem hs, le_refl]
  · rw [Set.indicator_of_notMem ht]
    by_cases hs : v ∈ {z : V | s < ‖z‖ ^ 2}
    · rw [Set.indicator_of_mem hs]
      exact mul_nonneg (sq_nonneg _) hv
    · simp only [Set.indicator_of_notMem hs, le_refl]

end Landau
