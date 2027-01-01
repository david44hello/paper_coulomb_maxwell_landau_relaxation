-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SmallFiber
public import Landau.Shell

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Pointwise entropy estimate from the tangent bound for the logarithm.
A choice of B ≥ 1 avoids conditioning on the high-density set. -/
theorem log_tangent {x p B : ℝ} (hx : 0 ≤ x) (hp : 1 < p) (hb : 1 ≤ B) :
    let t := (√x - 1)^2
    eta x ≤ (11 + 4/(p-1)*log B) * t + 4/(p-1)/B * t ^ p := by
  intro t
  have ht : 0 ≤ t := sq_nonneg _
  have hB : 0 < B := by linarith
  have hk : 0 < p - 1 := by linarith
  have hlog := Real.log_nonneg hb
  have hterm : 0 ≤ 4/(p-1)/B * t ^ p := by positivity
  rcases le_total x 4 with h | h
  · have h1 : 3 ≤ 11 + 4/(p-1)*log B := by
      have h2 : 0 ≤ 4/(p-1)*log B := by positivity
      linarith
    exact (small_density_eta hx h).trans
      ((mul_le_mul_of_nonneg_right h1 ht).trans (le_add_of_nonneg_right hterm))
  have hroot : 2 ≤ √x := by
    exact (Real.le_sqrt (by norm_num) hx).mpr (by linarith)
  have ht1 : 1 ≤ t := by unfold t; nlinarith
  have htp : 0 < t := by linarith
  have hx4 : x ≤ 4*t := by
    unfold t
    nlinarith [Real.sq_sqrt hx, mul_nonneg (sub_nonneg.mpr hroot) (Real.sqrt_nonneg x)]
  have hlog4 : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hup : eta x ≤ 8*t + 4*t*log t := by
    have h1 := mul_le_mul_of_nonneg_right hx4 (Real.log_nonneg (by linarith : 1 ≤ x))
    have h2 := mul_le_mul_of_nonneg_left
      (log_le_log (by linarith : 0 < x) hx4) (by positivity : 0 ≤ 4*t)
    rw [log_mul (by norm_num) htp.ne'] at h2
    unfold eta
    nlinarith [mul_le_mul_of_nonneg_right hlog4 ht]
  have hpow : t * t ^ (p-1) = t ^ p := by
    calc
      t * t ^ (p-1) = t ^ ((p-1)+1) := by
        rw [Real.rpow_add htp, Real.rpow_one, mul_comm]
      _ = t ^ p := by rw [sub_add_cancel]
  have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < t^(p-1) / B)
  rw [Real.log_div (by positivity) hB.ne', Real.log_rpow htp] at hl
  have hlin := mul_le_mul_of_nonneg_left hl ht
  have hbnd : (p-1)*t*log t ≤ t*log B + t^p/B := by
    rw [← hpow, mul_div_assoc]
    linarith only [hlin, ht]
  have hfin : 4*t*log t ≤ 4/(p-1)*log B*t + 4/(p-1)/B*t^p := by
    convert mul_le_mul_of_nonneg_left hbnd (by positivity : 0 ≤ 4/(p-1)) using 1
    · field_simp
    · ring
  linarith

end Landau
