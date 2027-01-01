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

private lemma momentShift_rpow {t k : ℝ} (ht : 0 ≤ t) (hk : 1 < k) :
    (1 + t) ^ k ≤ (2 : ℝ) ^ (k - 1) * (1 + t ^ k) := by
  have hmid := (convexOn_rpow hk.le).2
    (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) from zero_le_one)
    (show t ∈ Set.Ici (0 : ℝ) from ht)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at hmid
  calc
    (1 + t) ^ k = ((2 : ℝ) * (1 / 2 * 1 + 1 / 2 * t)) ^ k := by
      rw [show (2 : ℝ) * (1 / 2 * 1 + 1 / 2 * t) = 1 + t by ring]
    _ = (2 : ℝ) ^ k * (1 / 2 * 1 + 1 / 2 * t) ^ k := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
    _ ≤ (2 : ℝ) ^ k * (1 / 2 * 1 + 1 / 2 * t ^ k) :=
      mul_le_mul_of_nonneg_left hmid (by positivity)
    _ = (2 : ℝ) ^ (k - 1) * (1 + t ^ k) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      ring

private lemma momentShift_pointwise (v : V) {k : ℝ} (hk : 1 < k) :
    ‖v‖ ^ (2 * k) ≤ (1 + ‖v‖ ^ 2) ^ k ∧
    (1 + ‖v‖ ^ 2) ^ k ≤ (2 : ℝ) ^ (k - 1) * (1 + ‖v‖ ^ (2 * k)) := by
  rw [Real.rpow_mul (norm_nonneg v), Real.rpow_two]
  constructor
  · exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by linarith)
  · exact momentShift_rpow (sq_nonneg _) hk

private lemma momentShift_integrable {n : ℕ} {k : ℝ} (hk : 1 < k)
    {F : Field n} (hf : Density (πN n) F) :
    Integrable (fun x : Gas n => (1 + ‖x 0‖ ^ 2) ^ k * F x) (πN n) := by
  have hF := density_integrable hf
  have hk0 : 0 ≤ k := by linarith
  refine (hF.const_mul ((1 + 3 * Count n) ^ k)).mono' ?_ ?_
  · have hw : Measurable (fun v : V => (1 + ‖v‖ ^ 2) ^ k) := by
      fun_prop
    have hev : Measurable (fun x : Gas n => x 0) :=
      measurable_pi_apply (0 : Idx n)
    exact ((hw.comp hev).mul hf.meas).aestronglyMeasurable
  · filter_upwards [gas_shell n, hf.nonneg] with x hx hfx
    have hx0 : ‖x 0‖ ^ 2 ≤ 3 * Count n := by
      rw [← hx.1]
      unfold energy
      exact Finset.single_le_sum (f := fun i : Idx n => ‖x i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ (0 : Idx n))
    change ‖(1 + ‖x 0‖ ^ 2) ^ k * F x‖ ≤ (1 + 3 * Count n) ^ k * F x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by linarith) hk0) hfx

theorem moment_sandwich {n : ℕ} {k : ℝ} (hk : 1 < k)
    {F : Field n} (hf : Density (πN n) F) :
    moment (πN n) F k ≤ shifted F k ∧
    shifted F k ≤ 2 ^ (k-1) * (1 + moment (πN n) F k) := by
  have hF := density_integrable hf
  have hs := momentShift_integrable hk hf
  have hle : ∀ᵐ x ∂πN n,
      ‖x 0‖ ^ (2 * k) * F x ≤ (1 + ‖x 0‖ ^ 2) ^ k * F x := by
    filter_upwards [hf.nonneg] with x hfx
    exact mul_le_mul_of_nonneg_right (momentShift_pointwise (x 0) hk).1 hfx
  have hm : Integrable (fun x : Gas n => ‖x 0‖ ^ (2 * k) * F x) (πN n) := by
    refine hs.mono' ?_ ?_
    · have hw : Measurable (fun v : V => ‖v‖ ^ (2 * k)) := by
        fun_prop
      have hev : Measurable (fun x : Gas n => x 0) :=
        measurable_pi_apply (0 : Idx n)
      exact ((hw.comp hev).mul hf.meas).aestronglyMeasurable
    · filter_upwards [hf.nonneg, hle] with x hfx hx
      change ‖‖x 0‖ ^ (2 * k) * F x‖ ≤ (1 + ‖x 0‖ ^ 2) ^ k * F x
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hx
  unfold moment shifted
  constructor
  · exact integral_mono_ae hm hs hle
  · calc
      (∫ x, (1 + ‖x 0‖ ^ 2) ^ k * F x ∂πN n) ≤
          ∫ x, (2 : ℝ) ^ (k - 1) * (F x + ‖x 0‖ ^ (2 * k) * F x) ∂πN n := by
        refine integral_mono_ae hs ((hF.add hm).const_mul ((2 : ℝ) ^ (k - 1))) ?_
        filter_upwards [hf.nonneg] with x hfx
        have hx := mul_le_mul_of_nonneg_right
          (momentShift_pointwise (x 0) hk).2 hfx
        rw [mul_assoc, add_mul, one_mul] at hx
        exact hx
      _ = (2 : ℝ) ^ (k - 1) * (1 + ∫ x, ‖x 0‖ ^ (2 * k) * F x ∂πN n) := by
        rw [integral_const_mul, integral_add hF hm, hf.mass]

end Landau
