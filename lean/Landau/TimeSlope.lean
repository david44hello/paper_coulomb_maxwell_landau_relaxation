-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkovInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem time_slope {P : ℝ → ℝ} {s : ℝ} (hp : DifferentiableAt ℝ P s) :
    Tendsto (fun t => (P s - P (s+t)) / t) (𝓝[>] (0:ℝ)) (𝓝 (-deriv P s)) ∧
    Tendsto (fun t => (P (s-t) - P s) / t) (𝓝[>] (0:ℝ)) (𝓝 (-deriv P s)) := by
  have hd : Tendsto (fun t : ℝ => (P (s + t) - P s) / t)
      (𝓝[≠] (0 : ℝ)) (𝓝 (deriv P s)) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hp.hasDerivAt)
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := by
    apply nhdsWithin_mono
    intro t ht
    exact ne_of_gt (show (0 : ℝ) < t from ht)
  have hn : Tendsto (fun t : ℝ => -t) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [neg_zero] using h0.neg
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact neg_ne_zero.mpr (ne_of_gt (show (0 : ℝ) < t from ht))
  constructor
  · simpa only [← neg_div, neg_sub] using (hd.mono_left hle).neg
  · simpa only [Function.comp_def, div_neg, neg_neg, sub_eq_add_neg] using
      hd.neg.comp hn

end Landau
