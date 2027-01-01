-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MollNeg

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff Convolution
open ContinuousLinearMap
namespace Mollify
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private lemma kernel_compact (n k : ℕ) : HasCompactSupport (kernel n k) := by
  unfold kernel
  exact (bump n k).hasCompactSupport_normed

private lemma kernel_smooth (n k : ℕ) : ContDiff ℝ ∞ (kernel n k) := by
  unfold kernel
  exact (bump n k).contDiff_normed

theorem avg_smooth {f : Gas n → E} (hf : LocallyIntegrable f (flatVol n)) (k : ℕ) :
    ContDiff ℝ ∞ (avg k f) := by
  unfold avg
  exact (kernel_compact n k).contDiff_convolution_left (lsmul ℝ ℝ) (kernel_smooth n k) hf

end Mollify

end Landau
