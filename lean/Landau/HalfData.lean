-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace HalfProfile

theorem derivatives {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ici 0)) :
    ∃ u v : ℝ → ℝ, (∀ x ∈ Ici (0:ℝ), HasDerivWithinAt f (u x) (Ici 0) x) ∧
      (∀ x ∈ Ici (0:ℝ), HasDerivWithinAt u (v x) (Ici 0) x) ∧ ContinuousOn v (Ici 0) := by
  change ContDiffOn ℝ (1+1) f (Ici 0) at hf
  obtain ⟨h₁,_,h₂⟩ := (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hf
  obtain ⟨h₃,h₄⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp h₂
  exact ⟨_,_,fun x h => (h₁ x h).hasDerivWithinAt,fun x h => (h₃ x h).hasDerivWithinAt,h₄⟩

end HalfProfile

end Landau
