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

private lemma polynomial_tail_pointwise {r k L : ℝ} (hr : 0 ≤ r)
    (hk : 1 < k) (hL : 0 < L) (ht : L / 7 < r ^ 2) :
    r ^ 2 ≤ 7 ^ (k - 1) * L ^ (-(k - 1)) * r ^ (2 * k) := by
  have h7 : (0 : ℝ) < 7 := by norm_num
  have ht0 : 0 < L / 7 := div_pos hL h7
  have hr2 : 0 < r ^ 2 := ht0.trans ht
  have hcoef : (7 : ℝ) ^ (k - 1) * L ^ (-(k - 1)) =
      ((L / 7) ^ (k - 1))⁻¹ := by
    rw [Real.rpow_neg hL.le, Real.div_rpow hL.le h7.le,
      div_eq_mul_inv, mul_inv_rev, inv_inv]
  have hpow : r ^ (2 * k) = (r ^ 2) ^ k := by
    rw [Real.rpow_mul hr, Real.rpow_two]
  rw [hcoef, hpow, le_inv_mul_iff₀ (Real.rpow_pos_of_pos ht0 _)]
  calc
    (L / 7) ^ (k - 1) * r ^ 2 ≤ (r ^ 2) ^ (k - 1) * r ^ 2 :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow ht0.le ht.le (sub_nonneg.mpr hk.le)) hr2.le
    _ = (r ^ 2) ^ k := by
      have hadd := Real.rpow_add hr2 (k - 1) 1
      rw [sub_add_cancel, Real.rpow_one] at hadd
      exact hadd.symm

private lemma polynomial_moment_integrable {n : ℕ} {F : Field n}
    (hf : Density (πN n) F) {k : ℝ} (hk : 0 ≤ k) :
    Integrable (fun x : Gas n => ‖x 0‖ ^ (2 * k) * F x) (πN n) := by
  have hm : Measurable (fun x : Gas n => ‖x 0‖ ^ (2 * k)) := by
    fun_prop
  refine ((density_integrable hf).const_mul ((3 * Count n) ^ k)).mono'
    (hm.mul hf.meas).aestronglyMeasurable ?_
  filter_upwards [gas_shell n, hf.nonneg] with x hx hfx
  have hle : ‖x 0‖ ^ 2 ≤ 3 * Count n := by
    rw [← hx.1]
    unfold energy
    exact Finset.single_le_sum (f := fun i : Idx n => ‖x i‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ (0 : Idx n))
  change ‖‖x 0‖ ^ (2 * k) * F x‖ ≤ (3 * Count n) ^ k * F x
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hfx),
    Real.rpow_mul (norm_nonneg (x 0)), Real.rpow_two]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (sq_nonneg _) hle hk) hfx

theorem polynomial_tail {n : ℕ} {F : Field n} (hf : Density (πN n) F)
    {k L : ℝ} (hk : 1 < k) (hL : 0 < L) :
    tail F (L / 7) ≤ 7 ^ (k-1) * L ^ (-(k-1)) * moment (πN n) F k := by
  let s : Set (Gas n) := {v | L / 7 < ‖v 0‖ ^ 2}
  let c : ℝ := 7 ^ (k - 1) * L ^ (-(k - 1))
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  have hs : MeasurableSet s := by
    have hm : Measurable (fun v : Gas n => ‖v 0‖ ^ 2) := by fun_prop
    exact measurableSet_lt measurable_const hm
  have hi : Integrable (fun x : Gas n => ‖x 0‖ ^ 2 * F x) (πN n) := by
    simpa only [mul_one, Real.rpow_two] using
      (polynomial_moment_integrable hf (show (0 : ℝ) ≤ 1 from zero_le_one))
  have hj := polynomial_moment_integrable hf (show 0 ≤ k by linarith)
  change (∫ x in s, ‖x 0‖ ^ 2 * F x ∂πN n) ≤
    c * (∫ x, ‖x 0‖ ^ (2 * k) * F x ∂πN n)
  rw [← integral_indicator hs, ← integral_const_mul]
  refine integral_mono_ae (hi.indicator hs) (hj.const_mul c) ?_
  filter_upwards [hf.nonneg] with x hx
  change s.indicator (fun y : Gas n => ‖y 0‖ ^ 2 * F y) x ≤
    c * (‖x 0‖ ^ (2 * k) * F x)
  by_cases hxs : x ∈ s
  · rw [Set.indicator_of_mem hxs, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (polynomial_tail_pointwise (norm_nonneg (x 0)) hk hL hxs) hx
  · rw [Set.indicator_of_notMem hxs]
    exact mul_nonneg hc
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg (x 0)) _) hx)

end Landau
