-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockTest
public import Landau.NLNormalize

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Duality

variable {f a b : V → ℝ} {K L ε r : ℝ} {μ ν : Measure V}

def trim (K x : ℝ) := max (-K) (min K x)
def logTest (f : V → ℝ) (n : ℕ) (v : V) :=
  if 0 < f v then trim n (log (f v / maxwellian v)) else -(n:ℝ)

def Lip (L : ℝ) (a : V → ℝ) := ∀ u v, |a u - a v| ≤ L*‖u-v‖
def Below (K : ℝ) (a : V → ℝ) := ∀ x, |a x| ≤ K

def value (μ ν : Measure V) (a : V → ℝ) :=
  (∫ x, a x ∂μ) - (∫ x, exp (a x) ∂ν) + 1

end Duality

end Landau
