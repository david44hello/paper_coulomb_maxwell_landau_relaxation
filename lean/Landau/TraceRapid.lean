-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SmoothApprox

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace TraceL2
variable {n : ℕ}

private lemma rapid_geometric :
    (∑' k : ℕ, ENNReal.ofReal ((1/2 : ℝ)^k)) < ⊤ := by
  have hs : Summable (fun k : ℕ => (1/2 : ℝ)^k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hnn : ∀ k : ℕ, 0 ≤ (1/2 : ℝ)^k := by
    intro k
    positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs]
  exact ENNReal.ofReal_lt_top

private lemma rapid_sections {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Z} [SigmaFinite ν] [IsProbabilityMeasure μ]
    (F : ℕ → Z × X → ℝ≥0∞)
    (hF : ∀ k, AEMeasurable (F k) (ν.prod μ))
    (hb : ∀ k, (∫⁻ p, F k p ∂ν.prod μ) ≤ ENNReal.ofReal ((1/2 : ℝ)^k)) :
    ∀ᵐ z ∂ν, (∑' k, ∫⁻ x, F k (z,x) ∂μ) < ⊤ := by
  let a : ℕ → Z → ℝ≥0∞ := fun k z => ∫⁻ x, F k (z,x) ∂μ
  have ha : ∀ k, AEMeasurable (a k) ν := by
    intro k
    first
    | exact (hF k).lintegral_prod_right'
    | exact (hF k).lintegral_prod_right
  have hab : ∀ k, (∫⁻ z, a k z ∂ν) ≤ ENNReal.ofReal ((1/2 : ℝ)^k) := by
    intro k
    change (∫⁻ z, ∫⁻ x, F k (z,x) ∂μ ∂ν) ≤ _
    rw [← lintegral_prod (F k) (hF k)]
    exact hb k
  have hsum : (∫⁻ z, ∑' k, a k z ∂ν) < ⊤ := by
    rw [lintegral_tsum ha]
    exact lt_of_le_of_lt (tsum_le_tsum hab) rapid_geometric
  have hmeas : AEMeasurable (fun z => ∑' k, a k z) ν :=
    AEMeasurable.tsum ha
  exact ae_lt_top' hmeas hsum.ne

private lemma rapid_tendsto {a : ℕ → ℝ≥0∞} (ha : (∑' k, a k) < ⊤) :
    Tendsto a atTop (𝓝 0) := by
  first
  | exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top ha.ne
  | have hfin : ∀ k, a k ≠ ⊤ := by
      intro k
      exact (lt_of_le_of_lt (ENNReal.le_tsum a k) ha).ne
    have hs : Summable (fun k => (a k).toReal) :=
      ENNReal.summable_toReal ha.ne
    have hback : ∀ k, ENNReal.ofReal (a k).toReal = a k :=
      fun k => ENNReal.ofReal_toReal (hfin k)
    simpa only [Function.comp_def, hback, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hs.tendsto_atTop_zero

private lemma rapid_norm_two_of_measurable {X E : Type} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} (g : X → E)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm g 2 μ = (∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ) ^ (1/2 : ℝ) := by
  have hpow (a : ℝ≥0∞) : a ^ (2 : ℝ) = a ^ (2 : ℕ) := by
    simpa using ENNReal.rpow_natCast a 2
  have hn : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have ht : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have htwo : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [eLpNorm_eq_eLpNorm' hn ht, htwo]
  · simp only [eLpNorm', hpow]
  · exact hg

theorem rapid {X Z E : Type} [MeasurableSpace X] [MeasurableSpace Z]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ : Measure X} {ν : Measure Z} [SigmaFinite ν] [IsProbabilityMeasure μ]
    (f : ℕ → Z × X → E)
    (hf : ∀ k, AEStronglyMeasurable (f k) (ν.prod μ))
    (he : ∀ k, (∫⁻ p, ‖f k p‖ₑ ^ 2 ∂ν.prod μ) ≤ ENNReal.ofReal ((1/2:ℝ)^k)) :
    ∀ᵐ z ∂ν, Tendsto (fun k => eLpNorm (fun x => f k (z,x)) 2 μ) atTop (𝓝 0) := by
  let F : ℕ → Z × X → ℝ≥0∞ := fun k p => ‖f k p‖ₑ ^ 2
  have hF : ∀ k, AEMeasurable (F k) (ν.prod μ) := by
    intro k
    simp only [F, pow_two]
    exact (hf k).enorm.mul (hf k).enorm
  have hsec : ∀ᵐ z ∂ν, ∀ k : ℕ, AEStronglyMeasurable (fun x => f k (z,x)) μ := by
    refine ae_all_iff.mpr ?_
    intro k
    first
    | exact (hf k).prodMk_left
    | exact (hf k).prodMk_right
    | have h : ∀ᵐ z ∂ν, ∀ᵐ x ∂μ,
          f k (z,x) = (hf k).mk (f k) (z,x) := by
        first
        | exact ae_ae_of_ae_prod (hf k).ae_eq_mk
        | exact Measure.ae_ae_of_ae_prod (hf k).ae_eq_mk
      filter_upwards [h] with z hz
      have hm : Measurable (fun x : X => (z,x)) :=
        measurable_const.prodMk measurable_id
      exact ⟨fun x => (hf k).mk (f k) (z,x),
        (hf k).stronglyMeasurable_mk.comp_measurable hm, hz⟩
  filter_upwards [rapid_sections F hF he, hsec] with z hz hm
  have ht : Tendsto (fun k => ∫⁻ x, ‖f k (z,x)‖ₑ ^ 2 ∂μ) atTop (𝓝 0) :=
    rapid_tendsto hz
  have hc : Continuous (fun a : ℝ≥0∞ => a ^ (1/2 : ℝ)) := by
    fun_prop
  have hzero : (0 : ℝ≥0∞) ^ (1/2 : ℝ) = 0 :=
    ENNReal.zero_rpow_of_pos (by norm_num)
  have heq (k : ℕ) :
      eLpNorm (fun x => f k (z,x)) 2 μ =
        (∫⁻ x, ‖f k (z,x)‖ₑ ^ 2 ∂μ) ^ (1/2 : ℝ) :=
    rapid_norm_two_of_measurable _ (hm k)
  simp only [heq]
  simpa only [Function.comp_def, hzero] using (hc.tendsto 0).comp ht

end TraceL2

end Landau
