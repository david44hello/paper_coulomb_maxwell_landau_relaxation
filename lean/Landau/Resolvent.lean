-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.StrongPass

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

def resolventLimit (A : ℝ → Field n → ℝ≥0∞) (Q : Field n → ℝ≥0∞) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ f, MemLp f 2 (πN n) →
    ∀ u, Resolves Q t f u → ∀ v : ℝ → Field n,
      (∀ ε ∈ Ioc (0:ℝ) 1, Resolves (A ε) t f (v ε)) →
      Tendsto (fun ε => eLpNorm (v ε - u) 2 (πN n)) (𝓝[>] (0:ℝ)) (𝓝 0)

/-- Strong resolvent convergence implies locally uniform strong convergence of
the symmetric contraction semigroups. -/
def TrotterKato (n : ℕ) : Prop :=
  ∀ {A : ℝ → Field n → ℝ≥0∞} {Q : Field n → ℝ≥0∞} {U : ℝ → Flow n} {S : Flow n},
    (∀ ε ∈ Ioc (0:ℝ) 1, Generated (A ε) (U ε) ∧ hasResolvents (A ε)) →
    Generated Q S → hasResolvents Q → resolventLimit A Q → strongCompact U S

end Landau
