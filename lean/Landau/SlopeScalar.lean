-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FormSlope

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace FormSlope
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u : Field n} {t : ℝ}

theorem coefficient {A B C : ℝ}
    (h : ∀ s : ℝ, 0 ≤ -2*s*A - s^2*B + 2*s*C) : A = C := by
  by_contra hne
  have hd : 0 < |B| + 1 := by positivity
  have hp : 0 < (A-C)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hn : 0 < (2*(|B|+1)+B) * (A-C)^2 :=
    mul_pos (by linarith [neg_le_abs B, abs_nonneg B]) hp
  have he := h ((A-C) / (|B|+1))
  field_simp at he
  linarith

end FormSlope

end Landau
