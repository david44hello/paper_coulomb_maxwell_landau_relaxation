-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SphereData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace SphereCalculus
variable {n : ℕ} {x u v : Gas n} {q g : Field n} {b : ℝ → ℝ}
variable {ι : Type} [Fintype ι] {w : ι → Gas n}

theorem hessian (hq : ContDiffAt ℝ 2 q x) (z : Gas n) :
    secondAlong q x z = fderiv ℝ (fderiv ℝ q) x z z := by
  have hf : ContDiffAt ℝ 1 (fderiv ℝ q) x := hq.fderiv_right (by norm_num)
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt
  have hc : HasFDerivAt (fun _ : Gas n => z) (0 : Gas n →L[ℝ] Gas n) x :=
    hasFDerivAt_const _ _
  rw [secondAlong,(hd.clm_apply hc).fderiv]
  simp

end SphereCalculus

end Landau
