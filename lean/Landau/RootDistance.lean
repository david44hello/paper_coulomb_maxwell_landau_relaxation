-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem root_distance {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a - √b)^2 ≤ |a-b| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) (Real.sqrt_nonneg a)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hba) (Real.sqrt_nonneg b)]

private lemma root_distance_enorm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖√a - √b‖ₑ ^ (2 : ℝ) ≤ ‖a - b‖ₑ := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  change (‖√a - √b‖₊ : ℝ≥0∞) ^ (2 : ℕ) ≤ (‖a - b‖₊ : ℝ≥0∞)
  rw [sq, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  change ‖√a - √b‖ * ‖√a - √b‖ ≤ ‖a - b‖
  rw [← sq, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
  exact root_distance ha hb

private lemma root_eLpNorm_two_of_measurable
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (u : Ω → ℝ) (hu : AEStronglyMeasurable u μ) :
    eLpNorm u 2 μ =
      (∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  norm_num [eLpNorm, eLpNorm', hu, one_div]

private lemma root_eLpNorm_one_of_measurable
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (u : Ω → ℝ) (hu : AEStronglyMeasurable u μ) :
    eLpNorm u 1 μ = ∫⁻ x, ‖u x‖ₑ ∂μ := by
  norm_num [eLpNorm, eLpNorm', hu, one_div]

theorem root_L2_of_L1 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hfm : ∀ k, AEStronglyMeasurable (f k) μ) (hgm : AEStronglyMeasurable g μ)
    (hf : ∀ k, ∀ᵐ x ∂μ, 0 ≤ f k x) (hg : ∀ᵐ x ∂μ, 0 ≤ g x)
    (h : Tendsto (fun k => eLpNorm (f k - g) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => √(f k x) - √(g x)) 2 μ) atTop (𝓝 0) := by
  have hlim : Tendsto
      (fun k => (eLpNorm (f k - g) 1 μ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have hc : Continuous (fun z : ℝ≥0∞ => z ^ (1 / 2 : ℝ)) := by
      fun_prop
    simpa only [Function.comp_def,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      using (hc.tendsto (0 : ℝ≥0∞)).comp h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim (fun _ => bot_le) ?_
  intro k
  have hm : AEStronglyMeasurable (fun x => √(f k x) - √(g x)) μ :=
    (Real.continuous_sqrt.comp_aestronglyMeasurable (hfm k)).sub
      (Real.continuous_sqrt.comp_aestronglyMeasurable hgm)
  have hd : AEStronglyMeasurable (f k - g) μ :=
    (hfm k).sub hgm
  change eLpNorm (fun x => √(f k x) - √(g x)) 2 μ ≤
    (eLpNorm (f k - g) 1 μ) ^ (1 / 2 : ℝ)
  rw [root_eLpNorm_two_of_measurable _ hm,
    root_eLpNorm_one_of_measurable _ hd]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  refine lintegral_mono_ae ?_
  filter_upwards [hf k, hg] with x ha hb
  exact root_distance_enorm ha hb

end Landau
