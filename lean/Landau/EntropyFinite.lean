-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem finite_at_cost {n : ℕ} {A γ : ℝ} (ha : 0 < A) (h : Unconditional A γ)
    (hn : 4 ≤ n) {F : Field n} (hd : Density (πN n) F)
    (hp : production γ F ≠ ⊤) : FiniteH (πN n) F := by
  by_contra hf
  have hb := h n hn F hd
  rw [entropy, if_neg hf] at hb
  let c : ℝ≥0∞ := ENNReal.ofReal (A * (6 * Count n) ^ (|γ| / 2))
  have hc : c⁻¹ ≠ 0 := by simp [c]
  change (⊤ : ℝ≥0∞) * c⁻¹ ≤ production γ F at hb
  rw [ENNReal.top_mul hc] at hb
  exact hp (le_antisymm le_top hb)

end Landau
