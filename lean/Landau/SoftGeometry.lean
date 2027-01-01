-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

private lemma norm_sq_le_twice_sub_sq (v w : V) :
    ‖v‖^2 ≤ 2 * ‖v-w‖^2 + 2 * ‖w‖^2 := by
  have h : ‖v‖ ≤ ‖v-w‖ + ‖w‖ := by
    simpa only [sub_add_cancel] using (norm_add_le (v-w) w)
  have hs := pow_le_pow_left₀ (norm_nonneg v) h 2
  nlinarith only [hs, sq_nonneg (‖v-w‖ - ‖w‖)]

theorem near_sizes (v w : V) (h : ‖v-w‖^2 < size v w / 16) :
    size v w ≤ 4 * weight v ∧ size v w ≤ 4 * weight w := by
  unfold size weight at h ⊢
  have hv := norm_sq_le_twice_sub_sq v w
  have hw := norm_sq_le_twice_sub_sq w v
  rw [norm_sub_rev w v] at hw
  constructor
  · linarith only [h, hw, sq_nonneg ‖v‖]
  · linarith only [h, hv, sq_nonneg ‖w‖]

theorem separated_size (v w : V) (hv : 100 ≤ ‖v‖^2) (hw : ‖w‖^2 ≤ 12) :
    size v w / 16 ≤ ‖v-w‖^2 := by
  unfold size weight
  linarith only [hv, hw, norm_sq_le_twice_sub_sq v w]

end Soft

end Landau
