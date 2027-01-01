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

theorem log_gas (hs : 0 < s) (hp : 0 < p) (v : V) :
    log (p * gas s v / maxwellian v) =
    log p - 3 * log s + ((1 - (s^2)⁻¹)/2) * ‖v‖^2 := by
  have hc : 0 < (2 * π) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hm (w : V) : 0 < maxwellian w := by
    unfold maxwellian
    exact mul_pos hc (Real.exp_pos _)
  have hlog (w : V) :
      log (maxwellian w) =
        log ((2 * π) ^ (-(3 / 2 : ℝ))) - ‖w‖^2 / 2 := by
    unfold maxwellian
    rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, sub_eq_add_neg]
  have hscale : 0 < (s^3)⁻¹ := by positivity
  have hg : 0 < gas s v := mul_pos hscale (hm (s⁻¹ • v))
  rw [Real.log_div (mul_pos hp hg).ne' (hm v).ne',
      Real.log_mul hp.ne' hg.ne', gas,
      Real.log_mul hscale.ne' (hm (s⁻¹ • v)).ne',
      Real.log_inv, Real.log_pow, hlog, hlog,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs),
      mul_pow, inv_pow]
  norm_num <;> ring

end Bath

end Landau
