-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.VariationData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Variation
variable {n : ℕ} {x : Gas n} {M : Forms3 n} {e : Frame3} {d : Fin 3 → ℝ}
variable {a b c r s h L : Field n}

theorem second_congr (hf : a =ᶠ[𝓝 x] b) (z : Gas n) :
    secondAlong a x z = secondAlong b x z := by
  have h₁ : (fun y => fderiv ℝ a y z) =ᶠ[𝓝 x] (fun y => fderiv ℝ b y z) := by
    filter_upwards [hf.eventuallyEq_nhds] with y hy
    have hd : fderiv ℝ a y = fderiv ℝ b y := by
      apply Filter.EventuallyEq.fderiv_eq
      exact hy
    rw [hd]
  have h₂ : fderiv ℝ (fun y => fderiv ℝ a y z) x =
      fderiv ℝ (fun y => fderiv ℝ b y z) x := by
    apply Filter.EventuallyEq.fderiv_eq
    exact h₁
  unfold secondAlong
  rw [h₂]

end Variation

end Landau
