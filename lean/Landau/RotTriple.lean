-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ThreeInvariant
public import Landau.ActAssemble

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem invariant_three {n : ℕ} (C : Spectrum) (f : Gas n → ℝ≥0∞) (hf : Measurable f)
    (U : ParticleOp n) (hu : labelOrthogonal U) :
    three (fun u v w => f (act U (assemble C u v w))) =
        three (fun u v w => f (assemble C u v w)) := by
  let L : Row n →ₗᵢ[ℝ] Row n :=
    { toLinearMap := U.toLinearMap
      norm_map' := hu.1 }
  let E : Row n ≃ₗᵢ[ℝ] Row n := L.toLinearIsometryEquiv rfl
  simp_rw [act_assemble]
  exact three_rotate E hu.2 (fun u v w => f (assemble C u v w))

end Landau
