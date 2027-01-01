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

private lemma dot_regular_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a c : E → Gas n} (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c) :
    ContDiff ℝ 1 (fun z => dot (a z) (c z)) := by
  let D : Gas n →L[ℝ] Gas n →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap {
      toFun := dual
      map_add' := fun u v => by
        apply ContinuousLinearMap.ext
        intro x
        change dot (u + v) x = dot u x + dot v x
        simp [dot, inner_add_left, Finset.sum_add_distrib]
      map_smul' := fun t u => by
        apply ContinuousLinearMap.ext
        intro x
        change dot (t • u) x = t * dot u x
        simp [dot, inner_smul_left, Finset.mul_sum] }
  change ContDiff ℝ 1 (fun z => D (a z) (c z))
  exact (D.contDiff.comp ha).clm_apply hc

private lemma reflect_regular_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a c : E → Gas n} (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c)
    (hne : ∀ z, dot (a z) (a z) ≠ 0) :
    ContDiff ℝ 1 (fun z => reflect (a z) (c z)) := by
  unfold reflect
  have htwo : ContDiff ℝ 1 (fun _ : E => (2 : ℝ)) := contDiff_const
  exact hc.sub (((htwo.mul (dot_regular_aux ha hc)).div
    (dot_regular_aux ha ha) hne).smul ha)

theorem curve_regular (hu : 0 < dot u u)
    (h : ∀ t, dot (steer u v t) (steer u v t) ≠ 0) :
    ContDiff ℝ 1 (fun p : ℝ × Gas n => curve u v p.1 p.2) := by
  have hs : ContDiff ℝ 1 (fun p : ℝ × Gas n => steer u v p.1) := by
    unfold steer
    fun_prop
  have hu' : ContDiff ℝ 1 (fun _ : ℝ × Gas n => u) := contDiff_const
  have hx : ContDiff ℝ 1 (fun p : ℝ × Gas n => p.2) := contDiff_snd
  have hr : ContDiff ℝ 1 (fun p : ℝ × Gas n => reflect u p.2) :=
    reflect_regular_aux hu' hx (fun _ => hu.ne')
  unfold curve
  exact reflect_regular_aux hs hr (fun p => h p.1)

end SphereCalculus

end Landau
