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

theorem avg_map {f : Gas n → E} (hf : LocallyIntegrable f (flatVol n))
    (k : ℕ) (L : E →L[ℝ] ℝ) (x : Gas n) :
    L (avg k f x) = ∫ y, kernel n k (x-y) * L (f y) ∂flatVol n := by
  have hcompact : HasCompactSupport (kernel n k) := by
    unfold kernel
    exact (bump n k).hasCompactSupport_normed
  have hcont : Continuous (kernel n k) := by
    unfold kernel
    exact (bump n k).continuous_normed
  have hexists : ConvolutionExists (kernel n k) f
      (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) (flatVol n) :=
    HasCompactSupport.convolutionExists_left
      (lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) hcompact hcont hf
  have hint : Integrable (fun y => kernel n k (x-y) • f y) (flatVol n) :=
    (hexists x).integrable_swap
  have hswap : avg k f x = ∫ y, kernel n k (x-y) • f y ∂flatVol n := by
    unfold avg
    exact convolution_lsmul_swap
  have hcomm : ∫ y, L (kernel n k (x-y) • f y) ∂flatVol n =
      L (∫ y, kernel n k (x-y) • f y ∂flatVol n) :=
    ContinuousLinearMap.integral_comp_comm L hint
  rw [hswap, ← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [map_smul, smul_eq_mul]

end Mollify

end Landau
