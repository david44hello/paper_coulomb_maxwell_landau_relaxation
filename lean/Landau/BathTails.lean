-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathBasic
public import Landau.BathSampleFourth
public import Landau.BathTailBound

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

theorem sample_tails :
    ∃ D : ℝ, 0 < D ∧ ∀ R : ℝ, 2 ≤ R → ∀ L : ℝ, 0 < L →
      nlTail (sample R) L ≤ D * R^2 / L := by
  obtain ⟨D, hd, hg⟩ := fourth_scaling
  refine ⟨2 * D, by positivity, ?_⟩
  intro R hr L hl
  obtain ⟨hi, hb⟩ := fourth_mix hr hd hg
  obtain ⟨hs, _, _, hp, _⟩ := sample_bounds hr
  exact (fourth_tail (f := sample R) (fun v => (hp v).le)
    hs.continuous.measurable hi hl).trans
    (div_le_div_of_nonneg_right hb hl.le)

end Bath

end Landau
