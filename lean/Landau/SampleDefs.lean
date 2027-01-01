-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockTest

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sample

open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : ℕ → Ω → V} {f a b : V → ℝ} {δ r t : ℝ} {n : ℕ}

def batch (X : ℕ → Ω → V) (n : ℕ) (w : Ω) : Gas n :=
  fun i => X i.val w

def mean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : V → E) (x : Gas n) :=
  (Count n)⁻¹ • (∑ i, g (x i))

def accepted (n : ℕ) (a b : V → ℝ) (δ r t : ℝ) :=
  {v : Gas n | sampleStats v ∈ tempWindow δ ∧ r ≤ empirical a v ∧ empirical b v ≤ t}

end Sample

end Landau
