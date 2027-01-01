-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CollisionFields
public import Landau.FormLimit
public import Landau.MasterReal
public import Landau.ApproxDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

theorem master_of_real_bound {γ C : ℝ} (hc : 0 < C)
    (h : ∀ n : ℕ, 4 ≤ n → ∀ L : ℝ, 48 ≤ L → ∀ F : Field n, Good F →
      ∀ d : ℝ, atCost γ F d →
      Landau.h (πN n) F ≤ badEntropy F L + C*L^(|γ|/2)*d + C*tail F (L/7)) :
    Master γ C := by
  intro m hm L hL F hd hs hh
  have hpos : 0 < L := by linarith
  have hcoef : 0 < C * L^(|γ|/2) := by positivity
  by_cases hp : production γ F = ⊤
  · rw [hp,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcoef).ne',add_top,top_add]
    exact le_top
  have he := h m hm L hL F ⟨hd,hs,hh⟩ (production γ F).toReal
    ⟨ENNReal.toReal_nonneg,(ENNReal.ofReal_toReal hp).ge⟩
  rw [entropy,if_pos hh]
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  conv_rhs => rw [← ENNReal.ofReal_toReal hp,← ENNReal.ofReal_mul hcoef.le]
  exact ENNReal.ofReal_add_le.trans (add_le_add ENNReal.ofReal_add_le le_rfl)

end Landau
