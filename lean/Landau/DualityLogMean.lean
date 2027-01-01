-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.DualityDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Duality

variable {f a b : V → ℝ} {K L ε r : ℝ} {μ ν : Measure V}

private lemma abs_trim_le_self (hK : 0 ≤ K) (x : ℝ) :
    |trim K x| ≤ |x| := by
  have hx : -|x| ≤ x ∧ x ≤ |x| := abs_le.mp le_rfl
  unfold trim
  refine abs_le.mpr ⟨?_, ?_⟩
  · exact le_max_of_le_right
      (le_min ((neg_nonpos.mpr (abs_nonneg x)).trans hK) hx.1)
  · exact max_le ((neg_nonpos.mpr hK).trans (abs_nonneg x))
      ((min_le_right K x).trans hx.2)

private lemma eventually_trim_eq (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, trim n x = x := by
  obtain ⟨N, hN⟩ := exists_nat_gt |x|
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : |x| ≤ (n : ℝ) :=
    hN.le.trans (Nat.cast_le.mpr hn)
  obtain ⟨hl, hu⟩ := abs_le.mp h
  rw [trim, min_eq_right hu, max_eq_right hl]

private lemma logTest_measurable_aux (hf : Normalized f) (n : ℕ) :
    Measurable (logTest f n) := by
  have hM : Measurable maxwellian :=
    nontrivial_gaussian.1.density.meas
  have hlog : Measurable (fun v => log (f v / maxwellian v)) :=
    (hf.density.meas.div hM).log
  have htrim : Continuous (trim (n : ℝ)) := by
    unfold trim
    fun_prop
  unfold logTest
  exact Measurable.ite (measurableSet_lt measurable_const hf.density.meas)
    (htrim.measurable.comp hlog) measurable_const

private lemma integral_lawV_mul (hf : Normalized f) (g : V → ℝ) :
    (∫ v, g v ∂lawV f) = ∫ v, f v * g v := by
  have hm : Measurable (fun v => ENNReal.ofReal (f v)) :=
    hf.density.meas.ennreal_ofReal
  unfold lawV
  rw [integral_withDensity_eq_integral_toReal_smul]
  · apply integral_congr_ae
    filter_upwards [hf.density.nonneg] with v hv
    simp only [ENNReal.toReal_ofReal hv, smul_eq_mul]
  all_goals
    first
    | exact hm
    | exact hm.aemeasurable
    | exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
    | simp

private lemma logTest_mul_bound (hf : Normalized f) (n : ℕ) :
    ∀ᵐ v ∂(volume : Measure V),
      ‖f v * logTest f n v‖ ≤ ‖f v * log (f v / maxwellian v)‖ := by
  filter_upwards [hf.density.nonneg] with v hv
  by_cases hp : 0 < f v
  · simp only [logTest, if_pos hp, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_trim_le_self (Nat.cast_nonneg n) _) (abs_nonneg _)
  · have hz : f v = 0 := le_antisymm (le_of_not_gt hp) hv
    simp [hz]

private lemma logTest_mul_tendsto (hf : Normalized f) :
    ∀ᵐ v ∂(volume : Measure V),
      Tendsto (fun n : ℕ => f v * logTest f n v) atTop
        (𝓝 (f v * log (f v / maxwellian v))) := by
  filter_upwards [hf.density.nonneg] with v hv
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_trim_eq (log (f v / maxwellian v))] with n hn
  by_cases hp : 0 < f v
  · simp only [logTest, if_pos hp, hn]
  · have hz : f v = 0 := le_antisymm (le_of_not_gt hp) hv
    simp [hz]

theorem log_mean (hf : Normalized f) :
    Tendsto (fun n : ℕ => ∫ v, logTest f n v ∂lawV f) atTop (𝓝 (relativeH f)) := by
  have heq : (fun n : ℕ => ∫ v, logTest f n v ∂lawV f) =
      (fun n : ℕ => ∫ v, f v * logTest f n v) := by
    funext n
    exact integral_lawV_mul hf (logTest f n)
  rw [heq, relativeH]
  refine tendsto_integral_of_dominated_convergence
    (fun v => ‖f v * log (f v / maxwellian v)‖)
    ?_ hf.finite.norm (logTest_mul_bound hf) (logTest_mul_tendsto hf)
  intro n
  exact (hf.density.meas.mul (logTest_measurable_aux hf n)).aestronglyMeasurable

end Duality

end Landau
