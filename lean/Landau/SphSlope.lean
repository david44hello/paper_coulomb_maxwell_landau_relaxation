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

theorem slope_differential (hq : ContDiffAt ℝ 2 q x) (u v : Gas n) :
    slope u v (slope u v q) x =
      secondAlong q x (wedge u v x) + fderiv ℝ q x (wedge u v (wedge u v x)) := by
  have hq' : ContDiffAt ℝ 1 (fderiv ℝ q) x :=
    hq.fderiv_right (by norm_num)
  have hd := (hq'.differentiableAt (by simp)).hasFDerivAt
  have hw : HasFDerivAt (fun y => wedge u v y) (wedge u v) x :=
    (wedge u v).hasFDerivAt
  have hc : HasFDerivAt (fun _ : Gas n => wedge u v x)
      (0 : Gas n →L[ℝ] Gas n) x := by
    apply hasFDerivAt_const
  change fderiv ℝ (fun y => fderiv ℝ q y (wedge u v y)) x (wedge u v x) =
    fderiv ℝ (fun y => fderiv ℝ q y (wedge u v x)) x (wedge u v x) +
      fderiv ℝ q x (wedge u v (wedge u v x))
  rw [(hd.clm_apply hw).fderiv, (hd.clm_apply hc).fderiv]
  simp [add_comm]

end SphereCalculus

end Landau
