-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Resolvent

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

def awayZero (f : Field n) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᵐ x ∂πN n, a ≤ f x

def pastSlope (E : ℝ → ℝ) (h t : ℝ) := ENNReal.ofReal ((E (t-h) - E t) / h)

end Landau
