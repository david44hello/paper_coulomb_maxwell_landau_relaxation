-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathDefs
public import Landau.NLMeasure

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

private lemma relative_log_lower {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x - y ≤ x * log (x / y) := by
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  have hxy : x * (y / x) = y := by
    field_simp [hx.ne']
  rw [Real.log_div hy.ne' hx.ne', mul_sub x (y / x) 1, hxy, mul_one] at h
  rw [Real.log_div hx.ne' hy.ne']
  linarith only [h]

private lemma maxwellian_integrable_bath :
    Integrable maxwellian volume := by
  by_contra h
  have hz : (∫ v : V, maxwellian v) = 0 := integral_undef h
  rw [maxwell_mass] at hz
  exact one_ne_zero hz

theorem bounded_relative {f : V → ℝ} (hp : ∀ v, 0 < f v)
    (hm : Measurable f) (hi : Integrable f volume)
    (he : Integrable (fun v => ‖v‖^2 * f v) volume)
    {C : ℝ} (hc : 0 < C) (hb : ∀ v, f v ≤ C) :
    Integrable (fun v => f v * log (f v / maxwellian v)) volume := by
  let a : ℝ := (2 * π) ^ (-(3 / 2 : ℝ))
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hMpos (v : V) : 0 < maxwellian v := by
    exact mul_pos ha (Real.exp_pos (-(‖v‖ ^ 2 / 2)))
  have hMmeas : Measurable maxwellian := by
    change Measurable (fun v : V => a * exp (-(‖v‖ ^ 2 / 2)))
    fun_prop
  have hU : Integrable
      (fun v => f v * |log (C / a)| + ‖v‖ ^ 2 * f v * (1 / 2 : ℝ))
      volume :=
    (hi.mul_const |log (C / a)|).add (he.mul_const (1 / 2 : ℝ))
  refine (hU.add maxwellian_integrable_bath).mono' ?_ ?_
  · exact (hm.mul (hm.div hMmeas).log).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun v => ?_
    change ‖f v * log (f v / maxwellian v)‖ ≤
      f v * |log (C / a)| + ‖v‖ ^ 2 * f v * (1 / 2 : ℝ) + maxwellian v
    rw [Real.norm_eq_abs]
    have hv := hp v
    have hmv := hMpos v
    have hlow := relative_log_lower hv hmv
    have hu : log (f v / maxwellian v) ≤ log (C / a) + ‖v‖ ^ 2 / 2 := by
      rw [Real.log_div hv.ne' hmv.ne', Real.log_div hc.ne' ha.ne']
      change log (f v) - log (a * exp (-(‖v‖ ^ 2 / 2))) ≤ _
      rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp]
      linarith only [Real.log_le_log hv (hb v)]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h0 : 0 ≤ f v * |log (C / a)| + ‖v‖ ^ 2 * f v * (1 / 2 : ℝ) := by
        positivity
      linarith only [h0, hlow, hv]
    · have h1 := mul_le_mul_of_nonneg_left hu hv.le
      have h2 := mul_le_mul_of_nonneg_left (le_abs_self (log (C / a))) hv.le
      linarith only [h1, h2, hmv]

end Bath

end Landau
