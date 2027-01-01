-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem seven_scale {C R D e γ H : ℝ} (hc : 0 < C) (he : 0 < e) (hd : 0 ≤ D)
    (hl : H ≤ C * log (1+D) + R) :
    H ≤ C * ((2*e)^(-(|γ|/2)) * D) +
      |γ| * C / 2 * log (2*e+1) + R + C * log 2 := by
  let a : ℝ := |γ| / 2
  let A : ℝ := (2*e)^a
  let B : ℝ := (2*e+1)^a
  let x : ℝ := A⁻¹ * D
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity
  have hA : 0 < A :=
    Real.rpow_pos_of_pos (by positivity : 0 < 2*e) a
  have hB : 1 ≤ B :=
    Real.one_le_rpow (by linarith : 1 ≤ 2*e+1) ha
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hAB : A ≤ B :=
    Real.rpow_le_rpow (by positivity : 0 ≤ 2*e)
      (by linarith : 2*e ≤ 2*e+1) ha
  have hx : 0 ≤ x := mul_nonneg (inv_nonneg.mpr hA.le) hd
  have hxp : 0 < 1 + x := by linarith only [hx]
  have hAx : A * x = D := by
    dsimp only [x]
    rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul]
  have hprod : 1 + D ≤ 2 * B * (1 + x) := by
    calc
      1 + D ≤ 1 + D + (A + x) :=
        le_add_of_nonneg_right (add_nonneg hA.le hx)
      _ = (1 + A) * (1 + x) := by
        rw [← hAx]
        ring
      _ ≤ 2 * B * (1 + x) :=
        mul_le_mul_of_nonneg_right (by linarith only [hB, hAB]) hxp.le
  have hlogB : log B = a * log (2*e+1) :=
    Real.log_rpow (by positivity : 0 < 2*e+1) a
  have hlogx : log (1 + x) ≤ x := by
    linarith only [Real.log_le_sub_one_of_pos hxp]
  have hlog : log (1 + D) ≤ log 2 + a * log (2*e+1) + x := by
    calc
      log (1 + D) ≤ log (2 * B * (1 + x)) :=
        Real.log_le_log (by positivity) hprod
      _ = log 2 + a * log (2*e+1) + log (1 + x) := by
        rw [Real.log_mul (by positivity : 2 * B ≠ 0) hxp.ne',
          Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hBpos.ne', hlogB]
      _ ≤ log 2 + a * log (2*e+1) + x :=
        add_le_add le_rfl hlogx
  calc
    H ≤ C * log (1+D) + R := hl
    _ ≤ C * (log 2 + a * log (2*e+1) + x) + R :=
      add_le_add (mul_le_mul_of_nonneg_left hlog hc.le) le_rfl
    _ = C * ((2*e)^(-(|γ|/2)) * D) +
        |γ| * C / 2 * log (2*e+1) + R + C * log 2 := by
      dsimp only [x, A, a]
      rw [Real.rpow_neg (by positivity : 0 ≤ 2*e)]
      ring

end Landau
