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

theorem gap_total {μ : Measure (Gas n)} {f g : Gas n → E} {w : Field n}
    (hf : Integrable (sizeSq f) μ) (hw : Integrable w μ)
    (hm : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (h : ∀ x, ‖g x‖ ^ 2 ≤ w x)
    (hi : (∫ x, w x ∂μ) = ∫ x, sizeSq f x ∂μ) :
    Integrable (fun x => 2 * (w x + sizeSq f x) - ‖g x - f x‖^2) μ ∧
    (∀ x, 0 ≤ 2 * (w x + sizeSq f x) - ‖g x - f x‖^2) ∧
    (∫⁻ x, ‖g x - f x‖ₑ ^ 2 ∂μ) =
      ENNReal.ofReal ((∫ x, 4 * sizeSq f x ∂μ) -
        ∫ x, 2 * (w x + sizeSq f x) - ‖g x - f x‖^2 ∂μ) := by
  have hbound : ∀ x, ‖g x - f x‖ ^ 2 ≤ 2 * (w x + sizeSq f x) := by
    intro x
    change ‖g x - f x‖ ^ 2 ≤ 2 * (w x + ‖f x‖ ^ 2)
    calc
      ‖g x - f x‖ ^ 2 ≤ (‖g x‖ + ‖f x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      _ ≤ 2 * (w x + ‖f x‖ ^ 2) := by
        nlinarith only [h x, sq_nonneg (‖g x‖ - ‖f x‖)]
  have hsum : Integrable (fun x => 2 * (w x + sizeSq f x)) μ :=
    (hw.add hf).const_mul (2 : ℝ)
  have hdiff : Integrable (fun x => ‖g x - f x‖ ^ 2) μ := by
    refine hsum.mono' ?_ ?_
    · simp only [pow_two]
      exact (hg.sub hm).norm.mul (hg.sub hm).norm
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hbound x
  refine ⟨hsum.sub hdiff, fun x => sub_nonneg.mpr (hbound x), ?_⟩
  have heq :
      (∫ x, 4 * sizeSq f x ∂μ) -
        (∫ x, 2 * (w x + sizeSq f x) - ‖g x - f x‖ ^ 2 ∂μ) =
      ∫ x, ‖g x - f x‖ ^ 2 ∂μ := by
    rw [integral_sub hsum hdiff, integral_const_mul, integral_const_mul,
      integral_add hw hf, hi]
    ring
  rw [heq, ofReal_integral_eq_lintegral_ofReal hdiff
    (ae_of_all μ fun x => sq_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards with x
  rw [ENNReal.ofReal_pow (norm_nonneg _)]
  have hcoe (r : NNReal) : ENNReal.ofReal (r : ℝ) = (r : ℝ≥0∞) := by
    simp
  exact congrArg (fun t : ℝ≥0∞ => t ^ 2) (hcoe ‖g x - f x‖₊).symm

end Mollify

end Landau
