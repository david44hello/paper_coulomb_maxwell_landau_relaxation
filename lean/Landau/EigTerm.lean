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

theorem second_term
    (hprod : ∀ u v : Field n, ContDiffAt ℝ 2 u x → ContDiffAt ℝ 2 v x →
      u x = 0 → v x = 0 → ∀ z : Gas n,
      secondAlong (fun y => u y * v y) x z =
        2 * fderiv ℝ u x z * fderiv ℝ v x z)
    (ha : ContDiffAt ℝ 2 a x) (hb : ContDiffAt ℝ 2 b x)
    (hc : ContDiffAt ℝ 2 c x) (ha0 : a x = 0) (hb0 : b x = 0) (z : Gas n) :
    secondAlong (fun y => a y * b y * c y) x z =
      2 * fderiv ℝ a x z * fderiv ℝ b x z * c x := by
  have db : DifferentiableAt ℝ b x := hb.differentiableAt (by norm_num)
  have dc : DifferentiableAt ℝ c x := hc.differentiableAt (by norm_num)
  have hmul : (fun y => b y * c y) = b * c := by
    funext y
    simp only [Pi.mul_apply]
  have hbc : fderiv ℝ (fun y => b y * c y) x z =
      c x * fderiv ℝ b x z := by
    rw [hmul]
    simpa [hb0, smul_eq_mul, mul_comm] using
      congrArg (fun D : Gas n →L[ℝ] ℝ => D z) (fderiv_mul db dc)
  have hassoc : (fun y => a y * b y * c y) =
      (fun y => a y * (b y * c y)) := by
    funext y
    exact mul_assoc _ _ _
  rw [hassoc, hprod a (fun y => b y * c y) ha (hb.mul hc) ha0
    (by simp [hb0]) z, hbc]
  ring

end Variation

end Landau
