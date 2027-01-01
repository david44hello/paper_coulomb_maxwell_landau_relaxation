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

theorem weighted_change (hc : Continuous q) (hr : Regular q b x) (u v : Gas n)
    (hd : ContDiffAt ℝ 2 q x → slope u v (slope u v q) x =
      secondAlong q x (wedge u v x) + fderiv ℝ q x (wedge u v (wedge u v x))) :
    slope u v (weighted u v q b) x =
      deriv b (q x) * (slope u v q x * slope u v q x) +
      b (q x) * (secondAlong q x (wedge u v x) + fderiv ℝ q x (wedge u v (wedge u v x))) := by
  rcases hr with hz | ⟨hq, hb⟩
  · have hbe : b =ᶠ[𝓝 (q x)] (fun _ => (0 : ℝ)) := hz
    have ht : Tendsto q (𝓝 x) (𝓝 (q x)) := hc.continuousAt
    have hwe : weighted u v q b =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [ht.eventually hz] with y hy
      simp only [weighted, hy, zero_mul]
    have hdb : deriv b (q x) = 0 := by
      rw [hbe.deriv_eq]
      simp
    have hdw : fderiv ℝ (weighted u v q b) x = 0 := by
      rw [hwe.fderiv_eq]
      simp
    have hbx : b (q x) = 0 := hbe.eq_of_nhds
    simp [slope, hdw, hdb, hbx]
  · have hq' : DifferentiableAt ℝ q x :=
      hq.differentiableAt (by norm_num)
    have hb' : DifferentiableAt ℝ b (q x) :=
      hb.differentiableAt one_ne_zero
    have hdf : ContDiffAt ℝ 1 (fderiv ℝ q) x :=
      hq.fderiv_right (by norm_num)
    have hs : DifferentiableAt ℝ (slope u v q) x := by
      unfold slope
      exact (hdf.differentiableAt one_ne_zero).clm_apply
        (wedge u v).hasFDerivAt.differentiableAt
    have hbc := hb'.hasDerivAt.hasFDerivAt.comp x hq'.hasFDerivAt
    have hp := hbc.mul hs.hasFDerivAt
    rw [← hd hq]
    refine (congrArg (fun L : Gas n →L[ℝ] ℝ => L (wedge u v x)) hp.fderiv).trans ?_
    simp [slope, Function.comp_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul] <;> ring

end SphereCalculus

end Landau
