-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MasterReal
public import Landau.CapTail
public import Landau.PowerBad
public import Landau.PowerTail
public import Landau.WeightLower

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem master_capped {γ C : ℝ} (hc : 0 < C) (hm : Master γ C)
    {n : ℕ} (hn : 4 ≤ n) {F : Field n} (hg : Good F) {d : ℝ} (hd : atCost γ F d)
    {K : ℝ} (hk : 0 ≤ K) (hcap : Capped (πN n) F K)
    {L : ℝ} (hl : 48 ≤ L) :
    h (πN n) F ≤ (C+2) * L ^ (|γ|/2) * d + (C+2)*(1+K)*tail F (L/7) := by
  have hL : 0 < L := by linarith only [hl]
  have ht := tail_nonneg hg.1 (L / 7)
  have hkt := mul_nonneg hk ht
  have hckt := mul_nonneg hc.le hkt
  have hld : 0 ≤ L ^ (|γ| / 2) * d :=
    mul_nonneg (Real.rpow_nonneg hL.le _) hd.1
  have hmaster := master_real hc hm hn hg hd hl
  have hbad := bad_capped hg hk hcap hL
  linarith only [hmaster, hbad, ht, hkt, hckt, hld]

theorem master_power {γ C : ℝ} (hc : 0 < C) (hm : Master γ C)
    {n : ℕ} (hn : 4 ≤ n) {F : Field n} (hg : Good F) {d : ℝ} (hd : atCost γ F d)
    {k : ℝ} (hk : 1 < k) {L : ℝ} (hl : 48 ≤ L) :
    h (πN n) F ≤ (C+2) * L ^ (|γ|/2) * d +
      (C+2) * 7 ^ (k-1) * L ^ (-(k-1)) * totalPower F k := by
  letI := gas_probability n
  have hL : 0 < L := by linarith only [hl]
  have hcount : 0 < Count n := by
    unfold Count
    positivity
  have hh : 0 ≤ h (πN n) F :=
    div_nonneg (H_nonneg hg.1) hcount.le
  have hw : 0 ≤ weighted F (powerWeight k) :=
    hh.trans (power_lower hg hk).2
  have hmom : moment (πN n) F k ≤ totalPower F k := by
    unfold totalPower
    exact le_add_of_nonneg_left hw
  have hfac : 0 ≤ (7 : ℝ) ^ (k-1) * L ^ (-(k-1)) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hL.le _)
  have ht : tail F (L/7) ≤ 7 ^ (k-1) * L ^ (-(k-1)) * totalPower F k :=
    (polynomial_tail hg.1 hk hL).trans (mul_le_mul_of_nonneg_left hmom hfac)
  have hct := mul_le_mul_of_nonneg_left ht hc.le
  have hld : 0 ≤ L ^ (|γ| / 2) * d :=
    mul_nonneg (Real.rpow_nonneg hL.le _) hd.1
  have hmaster := master_real hc hm hn hg hd hl
  have hbad := bad_power hg hk hl
  linarith only [hmaster, hbad, hct, hld]

end Landau
