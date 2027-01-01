-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkovInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

/-- Representation of a conservative closed Dirichlet form by a symmetric
Markov semigroup. Finiteness on smooth functions ensures a dense domain. -/
def DirichletRepresentation : Prop :=
  ∀ (n : ℕ) (Q : Field n → ℝ≥0∞), DirichletEnergy Q →
    (∀ f, ContDiff ℝ ∞ f → Q f ≠ ⊤) → ∃ S : Flow n, Generated Q S

end Landau
