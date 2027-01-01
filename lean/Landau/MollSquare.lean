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

/-- The final scalar step of the square estimate. -/
private lemma scalar_step {a M B : ℝ} (ha : 0 ≤ a) (hM : a ≤ M)
    (hy : 2 * a * M ≤ a ^ 2 + B) : a ^ 2 ≤ B := by
  have h1 : a * a ≤ a * M := mul_le_mul_of_nonneg_left hM ha
  nlinarith [h1, hy]

/-- A bounded continuous real weight preserves integrability. -/
private lemma weight_integrable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (Gas n)} {w : Gas n → ℝ} {g : Gas n → F} {C : ℝ}
    (hw : Continuous w) (hC : ∀ y, ‖w y‖ ≤ C) (hg : Integrable g μ) :
    Integrable (fun y => w y • g y) μ := by
  have hm : AEStronglyMeasurable (fun y => w y • g y) μ :=
    AEStronglyMeasurable.smul hw.aestronglyMeasurable hg.aestronglyMeasurable
  refine Integrable.mono' (hg.norm.const_mul C) hm (ae_of_all _ fun y => ?_)
  show ‖w y • g y‖ ≤ C * ‖g y‖
  rw [_root_.norm_smul]
  exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)

/-- Square estimate for an average with a nonnegative weight of unit mass. -/
private lemma weighted_square {μ : Measure (Gas n)} {w : Gas n → ℝ} {g : Gas n → E}
    (hw : Integrable w μ) (h0 : ∀ y, 0 ≤ w y) (h1 : ∫ y, w y ∂μ = 1)
    (hg : Integrable (fun y => w y • g y) μ)
    (hs : Integrable (fun y => w y * ‖g y‖ ^ 2) μ) :
    ‖∫ y, w y • g y ∂μ‖ ^ 2 ≤ ∫ y, w y * ‖g y‖ ^ 2 ∂μ := by
  have hpt : ∀ y, ‖w y • g y‖ = w y * ‖g y‖ := by
    intro y
    rw [_root_.norm_smul, Real.norm_of_nonneg (h0 y)]
  have hn : Integrable (fun y => w y * ‖g y‖) μ :=
    hg.norm.congr (ae_of_all _ hpt)
  have hM : ‖∫ y, w y • g y ∂μ‖ ≤ ∫ y, w y * ‖g y‖ ∂μ :=
    calc ‖∫ y, w y • g y ∂μ‖ ≤ ∫ y, ‖w y • g y‖ ∂μ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ y, w y * ‖g y‖ ∂μ :=
          MeasureTheory.integral_congr_ae (ae_of_all _ hpt)
  have hY : ∀ a : ℝ, 2 * a * (∫ y, w y * ‖g y‖ ∂μ) ≤
      a ^ 2 + ∫ y, w y * ‖g y‖ ^ 2 ∂μ := by
    intro a
    have hp : ∀ y, 2 * a * (w y * ‖g y‖) ≤ a ^ 2 * w y + w y * ‖g y‖ ^ 2 := by
      intro y
      have hq : 0 ≤ w y * (a - ‖g y‖) ^ 2 := mul_nonneg (h0 y) (sq_nonneg _)
      have he : w y * (a - ‖g y‖) ^ 2 =
          a ^ 2 * w y + w y * ‖g y‖ ^ 2 - 2 * a * (w y * ‖g y‖) := by ring
      linarith
    have hl : Integrable (fun y => 2 * a * (w y * ‖g y‖)) μ := hn.const_mul (2 * a)
    have hc : Integrable (fun y => a ^ 2 * w y) μ := hw.const_mul (a ^ 2)
    have hr : Integrable (fun y => a ^ 2 * w y + w y * ‖g y‖ ^ 2) μ := hc.add hs
    calc 2 * a * (∫ y, w y * ‖g y‖ ∂μ) = ∫ y, 2 * a * (w y * ‖g y‖) ∂μ :=
          (MeasureTheory.integral_const_mul _ _).symm
      _ ≤ ∫ y, (a ^ 2 * w y + w y * ‖g y‖ ^ 2) ∂μ :=
          MeasureTheory.integral_mono hl hr hp
      _ = (∫ y, a ^ 2 * w y ∂μ) + ∫ y, w y * ‖g y‖ ^ 2 ∂μ :=
          MeasureTheory.integral_add hc hs
      _ = a ^ 2 + ∫ y, w y * ‖g y‖ ^ 2 ∂μ := by
          rw [MeasureTheory.integral_const_mul, h1, mul_one]
  exact scalar_step (norm_nonneg _) hM (hY _)

theorem mean_square {f : Gas n → E} (hf : Integrable f (flatVol n))
    (hs : Integrable (sizeSq f) (flatVol n)) (k : ℕ) (x : Gas n) :
    ‖avg k f x‖ ^ 2 ≤ avg k (sizeSq f) x := by
  have hcont : Continuous (kernel n k) := (bump n k).continuous_normed
  have hcomp : HasCompactSupport (kernel n k) := (bump n k).hasCompactSupport_normed
  have hint : Integrable (kernel n k) (flatVol n) := (bump n k).integrable_normed
  have hnon : ∀ y, 0 ≤ kernel n k y := fun y => (bump n k).nonneg_normed y
  have hone : ∫ y, kernel n k y ∂flatVol n = 1 := (bump n k).integral_normed
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcomp
  have hfx : Integrable (fun y => f (x - y)) (flatVol n) := hf.comp_sub_left x
  have hsx : Integrable (fun y => ‖f (x - y)‖ ^ 2) (flatVol n) := hs.comp_sub_left x
  have hg : Integrable (fun y => kernel n k y • f (x - y)) (flatVol n) :=
    weight_integrable hcont hC hfx
  have hq : Integrable (fun y => kernel n k y * ‖f (x - y)‖ ^ 2) (flatVol n) :=
    weight_integrable hcont hC hsx
  have e1 : avg k f x = ∫ y, kernel n k y • f (x - y) ∂flatVol n := by
    rfl
  have e2 : avg k (sizeSq f) x =
      ∫ y, kernel n k y * ‖f (x - y)‖ ^ 2 ∂flatVol n := by
    rfl
  rw [e1, e2]
  exact weighted_square (g := fun y => f (x - y)) hint hnon hone hg hq

end Mollify

end Landau
