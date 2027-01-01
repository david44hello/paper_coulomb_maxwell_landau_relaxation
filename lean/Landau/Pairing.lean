-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Regularization
public import Landau.GasReference
public import Landau.EntropyBasic

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

/-- Dual pairing on representatives. -/
def pairing (f g : Field n) := ∫ x, f x * g x ∂πN n

def stepError (S : Flow n) (f g : Field n) (δ : ℝ) :=
  δ⁻¹ • (S δ f - f) - g

def actionBound (b c t : ℝ) := if c = 0 then b*t else b/c

def TestEstimate (S : Flow n) (u v : Field n) (b c : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → pairing (S t u) v ≤
    pairing u v + actionBound b c t * (∫ x, u x ∂πN n)

end Landau
