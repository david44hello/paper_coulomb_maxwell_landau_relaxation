-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SquareFields
public import Landau.Pairing

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace GeneratorLimit

variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S U : Flow n} {f g G : Field n} {t s h η : ℝ}

theorem zero_limit {a : ℝ → ℝ≥0∞}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ t in 𝓝[>] (0:ℝ), a t ≤ ENNReal.ofReal (5*η)) :
    Tendsto a (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact (not_lt_of_ge (show (0 : ℝ≥0∞) ≤ b from bot_le) hb).elim
  · intro b hb
    obtain ⟨c, hc, hcb⟩ := exists_between hb
    have hct : c ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hcb le_top)
    have hpos : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hct
    filter_upwards [h (c.toReal / 5) (by positivity)] with t ht
    have heq : 5 * (c.toReal / 5) = c.toReal := by ring
    rw [heq, ENNReal.ofReal_toReal hct] at ht
    exact lt_of_le_of_lt ht hcb

end GeneratorLimit

end Landau
