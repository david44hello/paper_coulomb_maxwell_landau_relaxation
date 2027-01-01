-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PreEnergy

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace ClosureForm

variable {n : ℕ}

def pure (γ ε : ℝ) (f : Field n) := ellipticCore γ ε 0 f

def CostCauchy (q : Field n → ℝ≥0∞) : Prop :=
  ∀ (f : Field n) (u : ℕ → Field n), MemLp f 2 (πN n) →
    relaxedForm q f ≠ ⊤ → Recovers q f u →
    Tendsto (fun p : ℕ × ℕ => q (u p.1 - u p.2)) atTop (𝓝 0)

def FormGenerator : Prop :=
  ∀ (n : ℕ) (Q : Field n → ℝ≥0∞) (S : Flow n), Generated Q S →
    ∀ f g, MemLp f 2 (πN n) → MemLp g 2 (πN n) → Q f ≠ ⊤ →
      (∀ v, MemLp v 2 (πN n) → Q v ≠ ⊤ →
        (Q f).toReal ≤ (Q v).toReal + 2 * (∫ x, g x * (v x - f x) ∂πN n)) →
      hasGenerator S f g

end ClosureForm

end Landau
