-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection
public import Landau.NLNormalize

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}
open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

open MeasureTheory.Measure in
private lemma gaussian_half_maxwellian :
    Integrable (fun v : V => maxwellian ((1 / 2 : ℝ) • v)) volume := by
  have hne : (∫ v : V, maxwellian ((1 / 2 : ℝ) • v)) ≠ 0 := by
    rw [integral_comp_smul, maxwell_mass]
    simp only [smul_eq_mul, mul_one]
    positivity
  by_contra h
  exact hne (integral_undef h)

private lemma gaussian_eighth :
    Integrable (fun v : V => exp (-‖v‖^2 / 8)) volume := by
  let C : ℝ := (2 * π) ^ (-(3 / 2 : ℝ))
  have hC : 0 < C := by
    unfold C
    positivity
  refine (gaussian_half_maxwellian.const_mul C⁻¹).congr ?_
  filter_upwards with v
  change C⁻¹ * (C * exp (-(‖(1 / 2 : ℝ) • v‖^2 / 2))) =
    exp (-‖v‖^2 / 8)
  rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
  congr 1
  ring

private lemma gaussian_power_bound {x : ℝ} (hx : 0 ≤ x) (hk : 0 < k) :
    exp (-x^2 / 4) * x^(2*k) ≤
      exp (log (8*k) * k) * exp (-x^2 / 8) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    rw [Real.zero_rpow (show 2 * k ≠ 0 by positivity), mul_zero]
    positivity
  · have h8 : 0 < 8 * k := by positivity
    have hlog := Real.log_le_sub_one_of_pos
      (show 0 < x * x / (8 * k) by positivity)
    rw [Real.log_div (show x * x ≠ 0 by positivity) h8.ne',
      Real.log_mul h.ne' h.ne'] at hlog
    have hcancel : x * x / (8 * k) * k = x^2 / 8 := by
      field_simp <;> ring
    rw [Real.rpow_def_of_pos h, ← Real.exp_add, ← Real.exp_add,
      Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hlog hk.le, hcancel, hk]

theorem gaussian_power (hk : 5 ≤ k) :
    Integrable (fun v : V => exp (-‖v‖^2 / 4) * ‖v‖^(2*k)) volume := by
  have hk' : 0 < k := by linarith
  refine (gaussian_eighth.const_mul (exp (log (8*k) * k))).mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    fun_prop
  · filter_upwards with v
    change ‖exp (-‖v‖^2 / 4) * ‖v‖^(2*k)‖ ≤
      exp (log (8*k) * k) * exp (-‖v‖^2 / 8)
    have hn : 0 ≤ exp (-‖v‖^2 / 4) * ‖v‖^(2*k) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact gaussian_power_bound (norm_nonneg v) hk'

end Cluster

end Landau
