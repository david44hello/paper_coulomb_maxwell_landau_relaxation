-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference
public import Landau.EntropyBasic
public import Landau.EnergyMoment

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem small_master {γ C : ℝ} (hc : 0 < C) (hγ : γ ≤ 0)
    (hl : Unconditional C γ) {n : ℕ} (hn : 4 ≤ n) (hsmall : n ≤ 9)
    {L : ℝ} (hL : 48 ≤ L) {F : Field n} (hf : Density (πN n) F) :
    entropy F ≤ ENNReal.ofReal (C * (11/8 : ℝ) ^ (|γ|/2) * L ^ (|γ|/2)) *
      production γ F := by
  have hN : Count n ≤ 11 := by
    unfold Count
    exact_mod_cast (show n + 2 ≤ 11 by omega)
  have h6 : 0 < 6 * Count n := by
    unfold Count
    positivity
  have hL0 : 0 ≤ L := by linarith
  have hscale : 6 * Count n ≤ (11 / 8 : ℝ) * L := by
    linarith only [hN, hL]
  have hden : 0 < C * (6 * Count n) ^ (|γ| / 2) := by
    positivity
  have hne : ENNReal.ofReal (C * (6 * Count n) ^ (|γ| / 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hden).ne'
  have hbase : entropy F ≤
      ENNReal.ofReal (C * (6 * Count n) ^ (|γ| / 2)) * production γ F := by
    have hb := hl n hn F hf
    rw [ENNReal.div_le_iff'] at hb
    · simpa only [mul_comm] using hb
    all_goals simp [hne, hden, hden.not_ge] <;> positivity
  refine hbase.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal ?_) (by exact bot_le))
  rw [mul_assoc C, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 11 / 8) hL0]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow h6.le hscale (by positivity)) hc.le

end Landau
