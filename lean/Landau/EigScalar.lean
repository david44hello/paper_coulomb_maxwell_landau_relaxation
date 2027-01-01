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

theorem second_add (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x) (z : Gas n) :
    secondAlong (fun y => a y + b y) x z = secondAlong a x z + secondAlong b x z := by
  have hnear {f : Field n} (hf : ContDiffAt ℝ 2 f x) :
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := by
    apply hf.eventually <;> first | decide | norm_num
  have hsum {f g : Field n} {y : Gas n}
      (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) :
      fderiv ℝ (fun w => f w + g w) y z =
        fderiv ℝ f y z + fderiv ℝ g y z := by
    exact congrArg (fun D : Gas n →L[ℝ] ℝ => D z) (fderiv_add hf hg)
  have hd {f : Field n} (hf : ContDiffAt ℝ 2 f x) :
      DifferentiableAt ℝ (fun y => fderiv ℝ f y z) x := by
    have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) x := by
      apply hf.fderiv_right <;> first | decide | norm_num
    have hz : DifferentiableAt ℝ (fun _ : Gas n => z) x := by
      fun_prop
    exact (hdf.differentiableAt (by decide)).clm_apply hz
  have heq :
      (fun y => fderiv ℝ (fun w => a w + b w) y z) =ᶠ[𝓝 x]
        (fun y => fderiv ℝ a y z + fderiv ℝ b y z) := by
    filter_upwards [hnear ha, hnear hb] with y hay hby
    exact hsum (hay.differentiableAt (by decide)) (hby.differentiableAt (by decide))
  unfold secondAlong
  rw [heq.fderiv_eq (𝕜 := ℝ)]
  exact hsum (hd ha) (hd hb)

end Variation

end Landau
