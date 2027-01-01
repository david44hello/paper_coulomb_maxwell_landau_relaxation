-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CorePassage

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

theorem rotation_sub {f g : Field n} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (i j : Idx n) : rotation (f-g) i j = rotation f i j - rotation g i j := by
  funext x
  ext k
  change rotation (f - g) i j x k = rotation f i j x k - rotation g i j x k
  have hfx : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
  have hgx : DifferentiableAt ℝ g x := hg.differentiable (by simp) x
  rw [← rotation_speed, ← rotation_speed, ← rotation_speed]
  exact congrArg (fun L : Gas n →L[ℝ] ℝ => L (pairDirection i j k x))
    (fderiv_sub hfx hgx)

end ClosureForm

end Landau
