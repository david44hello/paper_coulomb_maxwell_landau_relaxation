-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.HarmonicData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Harmonics
open SphereCalculus
variable {n k j : ℕ} {f g h p u : Field n} {x : Gas n} {a : ℝ}

theorem constants (a : ℝ) (f : Field n) :
    dir (fun _ => a) f = 0 ∧ pair (fun _ => a) f = a * ∫ x, f x ∂πN n := by
  have hg (y : Gas n) : grad (fun _ => a) y = 0 := by
    have hd : fderiv ℝ (fun _ : Gas n => a) y = 0 := by
      apply HasFDerivAt.fderiv
      apply hasFDerivAt_const
    funext i
    simp only [grad, hd] <;> rfl
  have hs (y : Gas n) : sphereGrad (fun _ => a) y = 0 := by
    rw [sphereGrad, hg]
    funext i
    simp [tangentPart, center]
  constructor
  · simp [dir, hs, dot]
  · unfold pair
    rw [integral_const_mul]

end Harmonics

end Landau
