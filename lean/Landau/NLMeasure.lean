-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.EntropyBasic

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma gaussian_mass_three :
    (∫ v : V, exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) =
      (2 * π) ^ (3 / 2 : ℝ) := by
  have hd : Module.finrank ℝ V = 3 := by simp [V]
  have hc : π / (1 / 2 : ℝ) = 2 * π := by ring
  first
  | rw [integral_rexp_neg_mul_sq_norm]
  | rw [GaussianFourier.integral_rexp_neg_mul_sq_norm]
  rw [hd, hc]
  all_goals norm_num

theorem maxwell_mass : (∫ v : V, maxwellian v) = 1 := by
  have hp : 0 < 2 * π := by positivity
  have he : (fun v : V => exp (-(‖v‖ ^ 2 / 2))) =
      (fun v : V => exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) := by
    funext v
    apply congrArg Real.exp
    ring
  unfold maxwellian
  rw [integral_const_mul, he, gaussian_mass_three, Real.rpow_neg hp.le]
  exact inv_mul_cancel₀ (by positivity)

private lemma maxwell_integrable : Integrable maxwellian volume := by
  by_contra hn
  have hz : (∫ v : V, maxwellian v) = 0 := integral_undef hn
  exact one_ne_zero (maxwell_mass.symm.trans hz)

private lemma relative_lower_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * log (x / y) := by
  rcases eq_or_lt_of_le hx with he | hp
  · subst x
    rw [zero_mul]
    linarith
  · have hl := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hy hp)) hx
    rw [Real.log_div hy.ne' hp.ne', mul_sub x (y / x) 1,
      mul_comm x (y / x), div_mul_cancel₀ y hp.ne', mul_one] at hl
    rw [Real.log_div hp.ne' hy.ne']
    linarith only [hl]

theorem relative_nonneg {f : V → ℝ} (hf : Normalized f) :
    0 ≤ relativeH f := by
  have hi : Integrable f volume := density_integrable hf.density
  have hz : (∫ v : V, f v - maxwellian v) = 0 := by
    rw [integral_sub hi maxwell_integrable, hf.density.mass, maxwell_mass, sub_self]
  calc
    0 = ∫ v : V, f v - maxwellian v := hz.symm
    _ ≤ relativeH f := by
      unfold relativeH
      apply integral_mono_ae (hi.sub maxwell_integrable) hf.finite
      filter_upwards [hf.density.nonneg] with v hv
      apply relative_lower_bound hv
      unfold maxwellian
      positivity

end Landau
