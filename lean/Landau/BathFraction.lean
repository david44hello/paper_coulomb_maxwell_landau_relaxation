-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

theorem fraction_bounds (hr : 2 ≤ R) :
    0 < fraction R ∧ fraction R < 1 ∧ fraction R ≤ (R^2)⁻¹ ∧
    (1-fraction R) * (1/2:ℝ)^2 + fraction R * R^2 = 1 := by
  have hsq : 4 ≤ R^2 := by
    nlinarith [sq_nonneg (R - 2)]
  have hpos : 0 < R^2 := by linarith
  have hden : 0 < 4*R^2 - 1 := by linarith
  unfold fraction
  refine ⟨div_pos (by norm_num) hden, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hden]
    linarith
  · rw [← one_div, div_le_div_iff₀ hden hpos]
    linarith
  · field_simp [hden.ne'] <;> ring

end Bath

end Landau
