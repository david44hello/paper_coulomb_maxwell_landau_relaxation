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

theorem first_sum (ha : ContDiffAt ℝ 2 a x)
    (hr : ContDiffAt ℝ 2 r x) (hs : ContDiffAt ℝ 2 s x)
    (hb : ContDiffAt ℝ 2 b x) (hc : ContDiffAt ℝ 2 c x)
    (hh : ContDiffAt ℝ 2 h x) (hr0 : r x = 0) (hs0 : s x = 0) (z : Gas n) :
    fderiv ℝ (fun y => a y + r y * r y * b y + s y * s y * c y +
       r y * s y * h y) x z = fderiv ℝ a x z := by
  have diff : ∀ {f : Field n}, ContDiffAt ℝ 2 f x →
      DifferentiableAt ℝ f x := by
    intro f hf
    exact hf.differentiableAt (by norm_num)
  have da := (diff ha).hasFDerivAt
  have dr := (diff hr).hasFDerivAt
  have ds := (diff hs).hasFDerivAt
  have db := (diff hb).hasFDerivAt
  have dc := (diff hc).hasFDerivAt
  have dh := (diff hh).hasFDerivAt
  have drrb := (dr.mul dr).mul db
  have dssc := (ds.mul ds).mul dc
  have drsh := (dr.mul ds).mul dh
  have hd := ((da.add drrb).add dssc).add drsh
  have hfun : (fun y => a y + r y * r y * b y + s y * s y * c y +
      r y * s y * h y) = a + r * r * b + s * s * c + r * s * h := by
    funext y
    simp only [Pi.add_apply, Pi.mul_apply]
  rw [hfun]
  simpa [hr0, hs0] using
    congrArg (fun D : Gas n →L[ℝ] ℝ => D z) hd.fderiv

end Variation

end Landau
