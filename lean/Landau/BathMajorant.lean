-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

private lemma bath_rpow_bound {x : ℝ} (hx : 0 ≤ x)
    (hg : -3 ≤ γ) (hg' : γ ≤ 0) :
    x ^ (γ + 2) ≤ 1 + x ^ 2 + x⁻¹ := by
  rcases hx.eq_or_lt with h | h
  · subst x
    by_cases he : γ + 2 = 0
    · simp [he]
    · simp [Real.zero_rpow he]
  rcases le_total 1 x with h1 | h1
  · have hp : x ^ (γ + 2) ≤ x ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    rw [Real.rpow_two] at hp
    linarith only [hp, inv_nonneg.mpr hx]
  · have hp : x ^ (γ + 2) ≤ x ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge h h1 (by linarith)
    rw [Real.rpow_neg hx, Real.rpow_one] at hp
    linarith only [hp, sq_nonneg x]

theorem scaled_power (hg : -3 ≤ γ) (hg' : γ ≤ 0) (hr : 2 ≤ R) (v w : V) :
    ‖R • v - w‖^(γ+2) ≤ R^(γ+2) *
      (1 + 2*‖v‖^2 + 2*‖w‖^2 + ‖v-R⁻¹ • w‖⁻¹) := by
  have hR : 0 < R := by linarith
  have hscale : ‖R • v - w‖ = R * ‖v - R⁻¹ • w‖ := by
    calc
      ‖R • v - w‖ = ‖R • (v - R⁻¹ • w)‖ := by
        rw [smul_sub, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      _ = _ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hinv : R⁻¹ ≤ 1 := by
    rw [← one_div, div_le_iff₀ hR]
    linarith
  have hw : ‖R⁻¹ • w‖ ≤ ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact mul_le_of_le_one_left (norm_nonneg w) hinv
  have htri : ‖v - R⁻¹ • w‖ ≤ ‖v‖ + ‖w‖ :=
    (norm_sub_le v (R⁻¹ • w)).trans (add_le_add le_rfl hw)
  have hsq : ‖v - R⁻¹ • w‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    calc
      ‖v - R⁻¹ • w‖ ^ 2 ≤ (‖v‖ + ‖w‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
        nlinarith only [sq_nonneg (‖v‖ - ‖w‖)]
  rw [hscale, Real.mul_rpow hR.le (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hR.le _)
  have hp := bath_rpow_bound (norm_nonneg (v - R⁻¹ • w)) hg hg'
  linarith only [hp, hsq]

end Bath

end Landau
