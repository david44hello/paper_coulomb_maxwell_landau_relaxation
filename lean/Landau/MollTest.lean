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

theorem weak_test {u : Field n} {G : Gas n → Gas n} (h : WeakGas u G)
    (k : ℕ) (x : Gas n) (i : Idx n) (j : Fin 3) :
    (∫ y, u y * fderiv ℝ (kernel n k) (x-y)
        (Pi.single i (EuclideanSpace.single j 1)) ∂flatVol n) =
      ∫ y, kernel n k (x-y) * G y i j ∂flatVol n := by
  have hc : ContDiff ℝ ∞ (kernel n k) := (bump n k).contDiff_normed
  have hs : HasCompactSupport (kernel n k) := (bump n k).hasCompactSupport_normed
  let φ := fun y => kernel n k (x-y)
  have hφ : ContDiff ℝ ∞ φ := hc.comp (contDiff_const.sub contDiff_id)
  have hφs : HasCompactSupport φ := hs.comp_homeomorph (Homeomorph.subLeft x)
  have diff (y z : Gas n) : fderiv ℝ φ y z = - fderiv ℝ (kernel n k) (x-y) z := by
    have ht := ((hc.differentiable (by simp)) (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
    change fderiv ℝ (kernel n k ∘ fun w => x-w) y z = _
    rw [ht.fderiv]
    simp
  have ht := h.2.2 φ hφ hφs i j
  simp only [diff,mul_neg,integral_neg,neg_inj] at ht
  exact ht

end Mollify

end Landau
