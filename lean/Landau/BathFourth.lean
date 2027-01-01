-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathDefs
public import Landau.ClusterGaussianInt

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

private lemma maxwell_fourth_bound {x c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) :
    ‖x ^ 4 * (c * exp (-(x ^ 2 / 2)))‖ ≤
      c * exp (-(x ^ 2 / 2)) + c * (exp (-x ^ 2 / 4) * x ^ (2 * (5 : ℝ))) := by
  have hnonneg : 0 ≤ x ^ 4 * (c * exp (-(x ^ 2 / 2))) := by positivity
  have hpow : x ^ (2 * (5 : ℝ)) = x ^ (10 : ℕ) := by
    rw [show (2 : ℝ) * 5 = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, hpow]
  rcases le_total x 1 with h | h
  · have h4 : x ^ 4 ≤ 1 := by
      simpa using pow_le_pow_left₀ hx h 4
    calc
      x ^ 4 * (c * exp (-(x ^ 2 / 2)))
          ≤ c * exp (-(x ^ 2 / 2)) :=
            mul_le_of_le_one_left (by positivity) h4
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have h4 : x ^ 4 ≤ x ^ 10 :=
      pow_le_pow_right₀ h (by norm_num)
    have he : exp (-(x ^ 2 / 2)) ≤ exp (-x ^ 2 / 4) := by
      apply Real.exp_le_exp.mpr
      linarith [sq_nonneg x]
    calc
      x ^ 4 * (c * exp (-(x ^ 2 / 2)))
          = c * (exp (-(x ^ 2 / 2)) * x ^ 4) := by ring
      _ ≤ c * (exp (-x ^ 2 / 4) * x ^ 10) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul he h4 (by positivity) (by positivity)) hc
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem maxwell_fourth : Integrable (fun v => ‖v‖^4 * maxwellian v) volume := by
  have hd := nontrivial_gaussian.1.density
  have hm : Integrable maxwellian volume := density_integrable hd
  have hg := Cluster.gaussian_power (k := 5) le_rfl
  let c : ℝ := (2 * π) ^ (-(3 / 2 : ℝ))
  have hc : 0 ≤ c := by
    unfold c
    positivity
  refine (hm.add (hg.const_mul c)).mono' ?_ ?_
  · have hcont : Continuous (fun v : V => ‖v‖ ^ 4) := by fun_prop
    exact (hcont.measurable.mul hd.meas).aestronglyMeasurable
  · filter_upwards with v
    exact maxwell_fourth_bound (norm_nonneg v) hc

end Bath

end Landau
