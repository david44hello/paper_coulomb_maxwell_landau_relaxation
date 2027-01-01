-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockTest

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem restore_window {n : ℕ} {δ : ℝ} (hd : δ ≤ 1/4)
    {v : Gas n} (hv : sampleStats v ∈ tempWindow δ) :
    gasRadial v ∈ shell n ∧ affineTest (sampleStats v) (gasRadial v) = v := by
  have hc : 0 < Count n := by
    unfold Count
    positivity
  have h3 : 0 < 3 * Count n := by positivity
  have ht : (3 : ℝ) / 4 ≤ energy (center v) / (3 * Count n) := by
    have hw : |energy (center v) / (3 * Count n) - 1| ≤ δ := hv.2
    linarith only [hd, (abs_le.mp hw).1]
  have he : 0 < energy (center v) := by
    exact lt_of_lt_of_le (by positivity) ((le_div_iff₀ h3).mp ht)
  have hsum : (∑ i, center v i) = 0 := by
    have hcard : Fintype.card (Idx n) = n + 2 := Fintype.card_fin _
    have hcast (u : V) : (n + 2) • u = Count n • u := by
      simp only [Count, Nat.cast_smul_eq_nsmul]
    unfold center
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      hcard, hcast, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, sub_self]
  have hscale :
      (√(3 * Count n) / √(energy (center v))) ^ 2 * energy (center v) =
        3 * Count n := by
    rw [div_pow, Real.sq_sqrt h3.le, Real.sq_sqrt he.le,
      div_mul_cancel₀ _ he.ne']
  have hrestore :
      √(energy (center v) / (3 * Count n)) *
        (√(3 * Count n) / √(energy (center v))) = 1 := by
    rw [Real.sqrt_div he.le, div_mul_div_comm,
      mul_comm (√(energy (center v)))]
    exact div_self (mul_pos (Real.sqrt_pos.2 h3) (Real.sqrt_pos.2 he)).ne'
  constructor
  · constructor
    · unfold energy
      simp only [gasRadial, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        ← Finset.mul_sum]
      exact hscale
    · unfold gasRadial
      rw [← Finset.smul_sum, hsum, smul_zero]
  · funext i
    change (Count n)⁻¹ • (∑ j, v j) +
      √(energy (center v) / (3 * Count n)) •
        ((√(3 * Count n) / √(energy (center v))) • center v i) = v i
    rw [smul_smul, hrestore, one_smul, add_comm]
    simp only [center, sub_add_cancel]

end Landau
