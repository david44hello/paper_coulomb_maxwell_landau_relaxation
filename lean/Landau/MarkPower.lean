-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkSmooth

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma mark_power_le {γ r c b : ℝ} (hγ : -4 ≤ γ) (hg : γ ≤ 0)
    (hr : 0 ≤ r) (hc : 1 ≤ c) (hb : 0 ≤ b) (hu : r + 1 ≤ c * b) :
    (r + 1) ^ (|γ| / 2) ≤ c ^ (2 : ℕ) * b ^ (|γ| / 2) := by
  have ha : 0 ≤ |γ| / 2 := by positivity
  have ha' : |γ| / 2 ≤ (2 : ℝ) := by
    rw [abs_of_nonpos hg]
    linarith
  have hc' : c ^ (|γ| / 2) ≤ c ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hc
    simpa using ha'
  calc
    (r + 1) ^ (|γ| / 2) ≤ (c * b) ^ (|γ| / 2) :=
      Real.rpow_le_rpow (by linarith) hu ha
    _ = c ^ (|γ| / 2) * b ^ (|γ| / 2) :=
      Real.mul_rpow (by linarith) hb
    _ ≤ c ^ (2 : ℕ) * b ^ (|γ| / 2) :=
      mul_le_mul_of_nonneg_right hc' (Real.rpow_nonneg hb _)

theorem slow_power {γ L r : ℝ} (hγ : -4 ≤ γ) (hg : γ ≤ 0) (hl : 48 ≤ L)
    (hr : 0 ≤ r) (hu : r ≤ 8*L) :
    1 ≤ 81 * L ^ (|γ|/2) * (r+1) ^ (γ/2) := by
  have hr' : 0 < r + 1 := by linarith
  have hexp : γ / 2 = -(|γ| / 2) := by
    rw [abs_of_nonpos hg]
    ring
  have hpow := mark_power_le (c := 9) (b := L) hγ hg hr
    (by norm_num) (by linarith) (by linarith)
  rw [hexp, Real.rpow_neg hr'.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hr' _), one_mul]
  simpa only [show (9 : ℝ) ^ (2 : ℕ) = 81 by norm_num] using hpow

theorem fast_power {γ e r : ℝ} (hγ : -4 ≤ γ) (hg : γ ≤ 0) (he : 6 ≤ e)
    (hr : 0 ≤ r) (hu : r ≤ 2*e) :
    (2*e)^(-(|γ|/2)) ≤ 4 * (r+1)^(γ/2) := by
  have hr' : 0 < r + 1 := by linarith
  have he' : 0 < 2 * e := by linarith
  have hexp : γ / 2 = -(|γ| / 2) := by
    rw [abs_of_nonpos hg]
    ring
  have hpow := mark_power_le (c := 2) (b := 2 * e) hγ hg hr
    (by norm_num) he'.le (by linarith)
  rw [hexp, Real.rpow_neg he'.le, Real.rpow_neg hr'.le,
    ← one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.rpow_pos_of_pos he' _) (Real.rpow_pos_of_pos hr' _),
    one_mul]
  simpa only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using hpow

end Landau
