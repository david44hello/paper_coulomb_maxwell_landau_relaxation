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

theorem weighted_regular (hc : Continuous q) (hr : Regular q b x) (u v : Gas n) :
    ContDiffAt ℝ 1 (weighted u v q b) x := by
  rcases hr with hz | ⟨hq, hb⟩
  · have heq : weighted u v q b =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [(hc.tendsto x).eventually hz] with y hy
      change b (q y) = 0 at hy
      simp only [weighted, hy, zero_mul]
    have hzero : ContDiffAt ℝ 1 (fun _ : Gas n => (0 : ℝ)) x :=
      contDiffAt_const
    exact hzero.congr_of_eventuallyEq heq
  · have hq' : ContDiffAt ℝ 1 q x := hq.of_le (by norm_num)
    have hd : ContDiffAt ℝ 1 (fderiv ℝ q) x :=
      hq.fderiv_right (by norm_num)
    have hw : ContDiffAt ℝ 1 (wedge u v) x :=
      (wedge u v).contDiff.contDiffAt
    have hs : ContDiffAt ℝ 1 (slope u v q) x :=
      hd.clm_apply hw
    exact (hb.comp x hq').mul hs

end SphereCalculus

end Landau
