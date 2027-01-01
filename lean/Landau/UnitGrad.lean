-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.UnitSphereData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace UnitSphere

theorem gradient {g : Field 5} (hg : ContDiff ℝ ∞ g) (x : Gas 5) :
    grad (lift g) x = √(21:ℝ) • grad g (√(21:ℝ) • x) := by
  let L : Gas 5 →L[ℝ] Gas 5 :=
    √(21:ℝ) • ContinuousLinearMap.id ℝ (Gas 5)
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hf : HasFDerivAt (lift g) ((fderiv ℝ g (L x)).comp L) x :=
    (hd (L x)).hasFDerivAt.comp x L.hasFDerivAt
  have hL (v : Gas 5) : L v = √(21:ℝ) • v := rfl
  funext i
  ext k
  let v : Gas 5 := Pi.single i (EuclideanSpace.single k (1 : ℝ))
  change fderiv ℝ (lift g) x v =
    √(21:ℝ) • (fderiv ℝ g (L x) v)
  rw [hf.fderiv, ContinuousLinearMap.comp_apply, hL v, map_smul]

end UnitSphere

end Landau
