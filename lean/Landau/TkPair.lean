-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.StepData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace TimeStep
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u v : Field n} {h t s : ℝ}
variable {A : ℝ → Field n → ℝ≥0∞} {U : ℝ → Flow n}

theorem orbit_pair (hs : Generated Q S) (hf : MemLp f 2 (πN n))
    (hs' : 0 ≤ s) (ht : 0 ≤ t) :
    pairing (S s f) (S t f) = curve S f (s+t) := by
  unfold curve
  exact (pairing_semigroup hs hf hf hs' ht).symm

end TimeStep

end Landau
