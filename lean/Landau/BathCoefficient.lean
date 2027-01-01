-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathCross
public import Landau.BathWeights

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

theorem local_charge (hr : 2 ≤ R) (v w : V)
    (hc : ∀ x, 0 < cool R x) (hw : ∀ x, 0 < warm R x) :
    ‖cross (v-w) (√(sample R w) • slope R v - √(sample R v) • slope R w)‖^2 ≤
      4 * (warm R v * cool R w + warm R w * cool R v) * ‖cross v w‖^2 := by
  have hR : 0 < R := by linarith
  have hden : 0 < 2 * R^2 := by positivity
  have hq : (2 * R^2)⁻¹ ∈ Icc (0 : ℝ) 2 := by
    refine ⟨(inv_pos.mpr hden).le, ?_⟩
    rw [← one_div, div_le_iff₀ hden]
    nlinarith [sq_nonneg (R - 2)]
  have hs (x : V) : 0 < sample R x := add_pos (hc x) (hw x)
  unfold slope
  rw [cross_score, Real.sq_sqrt (hs v).le, Real.sq_sqrt (hs w).le]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [mul_comm (warm R w) (cool R v)]
  unfold coefficient sample
  exact score_variance (hc v) (hw v) (hc w) (hw w) hq

end Bath

end Landau
