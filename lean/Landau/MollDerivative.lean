-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MollNeg

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff Convolution
open ContinuousLinearMap
namespace Mollify
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem derivative {u : Field n} (hu : LocallyIntegrable u (flatVol n))
    (k : ℕ) (x z : Gas n) :
    fderiv ℝ (avg k u) x z =
      ∫ y, u y * fderiv ℝ (kernel n k) (x-y) z ∂flatVol n := by
  have hs : HasCompactSupport (kernel n k) := (bump n k).hasCompactSupport_normed
  have hc : ContDiff ℝ 1 (kernel n k) := (bump n k).contDiff_normed
  let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  have hex := (hs.fderiv ℝ).convolutionExists_left (A.precompL (Gas n))
    (hc.continuous_fderiv one_ne_zero) hu x
  unfold avg
  rw [(hs.hasFDerivAt_convolution_left A hc hu x).fderiv, convolution_eq_swap,
    ContinuousLinearMap.integral_apply hex.integrable_swap]
  exact integral_congr_ae (Eventually.of_forall fun y =>
    mul_comm (fderiv ℝ (kernel n k) (x-y) z) (u y))

end Mollify

end Landau
