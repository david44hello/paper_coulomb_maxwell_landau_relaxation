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

private lemma directional_differentiable (ha : ContDiffAt ℝ 2 a x) (z : Gas n) :
    DifferentiableAt ℝ (fun y => fderiv ℝ a y z) x := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ a) x :=
    ha.fderiv_right (by decide)
  have hz : DifferentiableAt ℝ (fun _ : Gas n => z) x := by
    fun_prop
  exact (hd.differentiableAt (by decide)).clm_apply hz

private lemma directional_mul (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (z : Gas n) :
    fderiv ℝ (fun y => a y * b y) x z =
      a x * fderiv ℝ b x z + b x * fderiv ℝ a x z := by
  have hp := ha.hasFDerivAt.mul hb.hasFDerivAt
  refine (congrArg (fun D : Gas n →L[ℝ] ℝ => D z) hp.fderiv).trans ?_
  rfl

theorem second_mul (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x)
    (h0 : a x = 0) (h1 : b x = 0) (z : Gas n) :
    secondAlong (fun y => a y * b y) x z =
      2 * fderiv ℝ a x z * fderiv ℝ b x z := by
  have da : DifferentiableAt ℝ a x := ha.differentiableAt (by decide)
  have db : DifferentiableAt ℝ b x := hb.differentiableAt (by decide)
  have hda := directional_differentiable ha z
  have hdb := directional_differentiable hb z
  have heq :
      (fun y => fderiv ℝ (fun w => a w * b w) y z) =ᶠ[𝓝 x]
        (fun y => a y * fderiv ℝ b y z + b y * fderiv ℝ a y z) := by
    filter_upwards [ha.eventually (by decide), hb.eventually (by decide)]
      with y hay hby
    exact directional_mul (hay.differentiableAt (by decide))
      (hby.differentiableAt (by decide)) z
  have hsum := (da.hasFDerivAt.mul hdb.hasFDerivAt).add
    (db.hasFDerivAt.mul hda.hasFDerivAt)
  unfold secondAlong
  rw [heq.fderiv_eq]
  refine (congrArg (fun D : Gas n →L[ℝ] ℝ => D z) hsum.fderiv).trans ?_
  simp only [h0, h1, zero_smul, zero_add]
  change fderiv ℝ b x z * fderiv ℝ a x z +
    fderiv ℝ a x z * fderiv ℝ b x z = _
  ring

end Variation

end Landau
