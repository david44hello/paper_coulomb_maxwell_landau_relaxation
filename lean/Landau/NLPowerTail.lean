-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.EntropyBasic

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma nl_energy_integrable_aux {f : V → ℝ} (hf : Normalized f) :
    Integrable (fun v => ‖v‖ ^ 2 * f v) := by
  by_contra h
  have he := hf.energy
  rw [integral_undef h] at he
  norm_num at he

private lemma nl_norm_rpow_aux (v : V) (k : ℝ) :
    ‖v‖ ^ (2 * k) = (‖v‖ ^ 2) ^ k := by
  rw [Real.rpow_mul (norm_nonneg v), Real.rpow_two]

private lemma nl_power_tail_aux {y k L b : ℝ} (hk : 1 < k)
    (hL : 0 < L) (hb : 0 < b) (hy : L / b < y) :
    y ≤ b ^ (k - 1) * L ^ (-(k - 1)) * y ^ k := by
  have ht : 0 < L / b := div_pos hL hb
  have hy0 : 0 < y := ht.trans hy
  have hc : b ^ (k - 1) * L ^ (-(k - 1)) =
      ((L / b) ^ (k - 1))⁻¹ := by
    rw [Real.rpow_neg hL.le, Real.div_rpow hL.le hb.le,
      div_eq_mul_inv, mul_inv_rev, inv_inv]
  rw [hc, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos ht _)]
  calc
    y * (L / b) ^ (k - 1) ≤ y * y ^ (k - 1) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht.le hy.le (sub_nonneg.mpr hk.le)) hy0.le
    _ = y ^ (1 : ℝ) * y ^ (k - 1) := by rw [Real.rpow_one]
    _ = y ^ k := by
      rw [← Real.rpow_add hy0, show (1 : ℝ) + (k - 1) = k by ring]

theorem nl_power_tail {f : V → ℝ} (hf : Normalized f) {k : ℝ} (hk : 1 < k)
    (hm : finiteMoment f (2*k)) {L : ℝ} (hL : 0 < L) {b : ℝ} (hb : 0 < b) :
    nlTail f (L/b) ≤ b^(k-1)*L^(-(k-1))*nlMoment f (2*k) := by
  have hcont : Continuous (fun z : V => ‖z‖ ^ 2) := by fun_prop
  have hs : MeasurableSet {z : V | L / b < ‖z‖ ^ 2} :=
    (isOpen_lt continuous_const hcont).measurableSet
  unfold finiteMoment at hm
  unfold nlTail nlMoment
  rw [← integral_indicator hs, ← integral_const_mul]
  refine integral_mono_ae ((nl_energy_integrable_aux hf).indicator hs)
    (hm.const_mul _) ?_
  filter_upwards [hf.density.nonneg] with v hv
  by_cases hz : v ∈ {z : V | L / b < ‖z‖ ^ 2}
  · rw [Set.indicator_of_mem hz]
    change ‖v‖ ^ 2 * f v ≤
      b ^ (k - 1) * L ^ (-(k - 1)) * (‖v‖ ^ (2 * k) * f v)
    rw [← mul_assoc, nl_norm_rpow_aux]
    exact mul_le_mul_of_nonneg_right (nl_power_tail_aux hk hL hb hz) hv
  · rw [Set.indicator_of_notMem hz]
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg hL.le _))
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg v) _) hv)

private lemma nl_moment_lower_aux {y k : ℝ} (hy : 0 ≤ y) (hk : 1 < k) :
    y ≤ 1 + y ^ k := by
  rcases le_total y 1 with h | h
  · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg hy k))
  · have hp := Real.rpow_le_rpow_of_exponent_le h hk.le
    rw [Real.rpow_one] at hp
    exact hp.trans (le_add_of_nonneg_left zero_le_one)

theorem nl_moment_lower {f : V → ℝ} (hf : Normalized f) {k : ℝ} (hk : 1 < k)
    (hm : finiteMoment f (2*k)) : 1 ≤ nlMoment f (2*k) := by
  have hd := density_integrable hf.density
  unfold finiteMoment at hm
  have hi : (∫ v, ‖v‖ ^ 2 * f v) ≤
      ∫ v, f v + ‖v‖ ^ (2 * k) * f v := by
    refine integral_mono_ae (nl_energy_integrable_aux hf) (hd.add hm) ?_
    filter_upwards [hf.density.nonneg] with v hv
    change ‖v‖ ^ 2 * f v ≤ f v + ‖v‖ ^ (2 * k) * f v
    rw [nl_norm_rpow_aux]
    have hp := nl_moment_lower_aux (sq_nonneg ‖v‖) hk
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hp hv
  rw [hf.energy, integral_add hd hm, hf.density.mass] at hi
  unfold nlMoment
  linarith

end Landau
