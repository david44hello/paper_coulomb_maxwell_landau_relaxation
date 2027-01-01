-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SmoothKernel

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff Convolution
open ContinuousLinearMap
namespace Mollify
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem avg_integral {g : Field n} (hg : Integrable g (flatVol n)) (k : ℕ) :
    Integrable (avg k g) (flatVol n) ∧ (∫ x, avg k g x ∂flatVol n) = ∫ x, g x ∂flatVol n := by
  have hk : Integrable (kernel n k) (flatVol n) :=
    (bump n k).integrable_normed
  have hone : (∫ x, kernel n k x ∂flatVol n) = 1 :=
    (bump n k).integral_normed
  have hint : Integrable (avg k g) (flatVol n) :=
    MeasureTheory.Integrable.integrable_convolution
      (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hk hg
  have htotal : (∫ x, avg k g x ∂flatVol n) =
      (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
        (∫ x, kernel n k x ∂flatVol n) (∫ x, g x ∂flatVol n) :=
    MeasureTheory.integral_convolution
      (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) hk hg
  refine ⟨hint, ?_⟩
  rw [htotal, hone, lsmul_apply, one_smul]

end Mollify

end Landau
