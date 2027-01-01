-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkSmooth

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem mark_nonnegative_test {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F s : Ω → ℝ} (hf : Density μ F) (hh : FiniteH μ F)
    (hi : Integrable (fun x => F x * s x) μ) (he : Integrable (fun x => exp (s x)) μ)
    {B : ℝ} (hb : ∫ x, exp (s x) ∂μ ≤ B) :
    (∫ x, F x * s x ∂μ) ≤ H μ F + B := by
  have hle : ∀ᵐ x ∂μ, F x * s x ≤ F x * log (F x) + exp (s x) := by
    filter_upwards [hf.nonneg] with x hx
    rcases hx.eq_or_lt with hz | hp
    · rw [← hz, zero_mul, zero_mul, zero_add]
      exact (Real.exp_pos _).le
    · have h : s x - log (F x) ≤ exp (s x - log (F x)) := by
        linarith [Real.add_one_le_exp (s x - log (F x))]
      rw [Real.exp_sub, Real.exp_log hp, le_div_iff₀ hp] at h
      linarith only [h]
  unfold FiniteH at hh
  unfold H
  calc
    _ ≤ ∫ x, F x * log (F x) + exp (s x) ∂μ :=
      integral_mono_ae hi (hh.add he) hle
    _ = (∫ x, F x * log (F x) ∂μ) + (∫ x, exp (s x) ∂μ) :=
      integral_add hh he
    _ ≤ _ := add_le_add le_rfl hb

end Landau
