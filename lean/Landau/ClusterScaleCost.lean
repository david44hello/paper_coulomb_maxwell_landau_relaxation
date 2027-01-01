-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs
public import Landau.TurnDerivative

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

private lemma scale_rotation (hu : ContDiff ℝ ∞ u) (Z : ℝ)
    (i j : Idx n) (x : Gas n) :
    rotation (scaleRoot u Z) i j x = (√Z)⁻¹ • rotation u i j x := by
  have hu' : DifferentiableAt ℝ u x := hu.differentiable (by simp) x
  have hd : fderiv ℝ (scaleRoot u Z) x = (√Z)⁻¹ • fderiv ℝ u x :=
    (hu'.hasFDerivAt.const_smul ((√Z)⁻¹)).fderiv
  ext k
  change rotation (scaleRoot u Z) i j x k = (√Z)⁻¹ * rotation u i j x k
  rw [← rotation_speed, ← rotation_speed]
  exact congrArg (fun d : Gas n →L[ℝ] ℝ => d (pairDirection i j k x)) hd

private lemma scale_rotation_sq (hu : ContDiff ℝ ∞ u) (hZ : 0 < Z)
    (i j : Idx n) (x : Gas n) :
    ENNReal.ofReal (‖rotation (scaleRoot u Z) i j x‖ ^ 2) =
      ENNReal.ofReal Z⁻¹ * ENNReal.ofReal (‖rotation u i j x‖ ^ 2) := by
  rw [scale_rotation hu, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    inv_pow, Real.sq_sqrt hZ.le, ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]

theorem scale_cost (hu : ContDiff ℝ ∞ u) (hZ : 0 < Z) (γ : ℝ) :
    cost γ (rotation (scaleRoot u Z)) =
      ENNReal.ofReal Z⁻¹ * cost γ (rotation u) := by
  unfold cost
  rw [mul_left_comm (ENNReal.ofReal Z⁻¹)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [← lintegral_const_mul']
  · apply lintegral_congr_ae
    filter_upwards with x
    rw [scale_rotation_sq hu hZ, mul_left_comm]
  · exact ENNReal.ofReal_ne_top

end Cluster

end Landau
