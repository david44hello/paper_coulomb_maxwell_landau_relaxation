-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Sequential lower semicontinuity implies lower semicontinuity. -/
private lemma sequential_lsc (f : ℝ → ℝ≥0∞)
    (h : ∀ x, ∀ g : ℕ → ℝ, Tendsto g atTop (𝓝 x) → f x ≤ liminf (fun i => f (g i)) atTop) :
    LowerSemicontinuous f := by
  refine lowerSemicontinuous_iff.2 fun x => ?_
  refine lowerSemicontinuousAt_iff_frequently.2 fun b hb => ?_
  obtain ⟨g, hg, hgb⟩ := Filter.exists_seq_forall_of_frequently hb
  have hlim : liminf (fun i => f (g i)) atTop ≤ b :=
    Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n => hgb n)
  exact (h x g hg).trans hlim

theorem sequential_lsc_measurable (f : ℝ → ℝ≥0∞)
    (h : ∀ x, ∀ g : ℕ → ℝ, Tendsto g atTop (𝓝 x) → f x ≤ liminf (fun i => f (g i)) atTop) :
    Measurable f := by
  exact (sequential_lsc f h).measurable

end Landau
