-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem log_threshold {q x y A B : ℝ} (hq : 0 < q) (hx : 1 ≤ x)
    (ha : 0 < A) (hB : 0 ≤ B) (hb : B ≤ A * (1 + x ^ (q+1)))
    (hy : A * exp (-x) < y) :
    log (exp 1 + B / y) ≤ (q + 5) * x := by
  have hx0 : 0 < x := by linarith
  have hq1 : 0 ≤ q + 1 := by linarith
  have hp : 1 ≤ x ^ (q + 1) := Real.one_le_rpow hx hq1
  have hp0 : 0 < x ^ (q + 1) := lt_of_lt_of_le zero_lt_one hp
  have he : 0 < exp x := Real.exp_pos x
  have hy0 : 0 < y := lt_trans (mul_pos ha (Real.exp_pos _)) hy
  have hay : A < y * exp x := by
    rw [Real.exp_neg, ← div_eq_mul_inv] at hy
    exact (div_lt_iff₀ he).mp hy
  have hdiv : B / y ≤ (1 + x ^ (q + 1)) * exp x := by
    apply (div_le_iff₀ hy0).2
    calc
      B ≤ A * (1 + x ^ (q + 1)) := hb
      _ ≤ (y * exp x) * (1 + x ^ (q + 1)) :=
        mul_le_mul_of_nonneg_right hay.le (by linarith)
      _ = (1 + x ^ (q + 1)) * exp x * y := by ring
  have hsum : exp 1 + B / y ≤ 3 * x ^ (q + 1) * exp x := by
    calc
      exp 1 + B / y ≤ exp x + (1 + x ^ (q + 1)) * exp x :=
        add_le_add (Real.exp_le_exp.mpr hx) hdiv
      _ = (2 + x ^ (q + 1)) * exp x := by ring
      _ ≤ 3 * x ^ (q + 1) * exp x :=
        mul_le_mul_of_nonneg_right (by linarith) he.le
  have hpos : 0 < exp 1 + B / y :=
    add_pos_of_pos_of_nonneg (Real.exp_pos _) (div_nonneg hB hy0.le)
  calc
    log (exp 1 + B / y) ≤ log (3 * x ^ (q + 1) * exp x) :=
      Real.log_le_log hpos hsum
    _ = log 3 + (q + 1) * log x + x := by
      rw [Real.log_mul (mul_pos (by norm_num : (0 : ℝ) < 3) hp0).ne' he.ne',
        Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hp0.ne',
        Real.log_rpow hx0, Real.log_exp]
    _ ≤ (q + 5) * x := by
      have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      have hlog := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos hx0) hq1
      linarith

theorem log_rate {q x κ t : ℝ} (hq : 0 < q) (hx : 1 ≤ x) (hk : 0 < κ)
    (ht : 0 ≤ t) (he : x = (κ*t)^(1/(q+1))) :
    κ * (((q+5)*x) ^ (-q)) * t = (q+5)^(-q) * x := by
  have hx0 : 0 < x := by linarith
  have hq1 : 0 < q + 1 := by linarith
  have hq5 : 0 ≤ q + 5 := by linarith
  have hpow : x ^ (q + 1) = κ * t := by
    rw [he, ← Real.rpow_mul (mul_nonneg hk.le ht),
      div_mul_cancel₀ _ hq1.ne', Real.rpow_one]
  calc
    κ * (((q + 5) * x) ^ (-q)) * t =
        (q + 5) ^ (-q) * (x ^ (-q) * (κ * t)) := by
      rw [Real.mul_rpow hq5 hx0.le]
      ring
    _ = (q + 5) ^ (-q) * x := by
      rw [← hpow, ← Real.rpow_add hx0,
        show -q + (q + 1) = 1 by ring, Real.rpow_one]

end Landau
