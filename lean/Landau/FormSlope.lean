-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkovInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace FormSlope
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u : Field n} {t : ℝ}

def plane (Q : Field n → ℝ≥0∞) (f g : Field n) : Prop :=
  ∀ v, MemLp v 2 (πN n) → Q v ≠ ⊤ →
    (Q f).toReal ≤ (Q v).toReal + 2 * (∫ x, g x * (v x - f x) ∂πN n)

def scalar (S : Flow n) (f u : Field n) (s : ℝ) := pairing (S s f) u

def tnorm (f : Field n) : ℝ := (eLpNorm f 2 (πN n)).toReal

def rightSlope (p : ℝ → ℝ) (t h : ℝ) := (p (t + h) - p t)/h

def slopes (S : Flow n) (f g : Field n) : Prop :=
  ∀ u, MemLp u 2 (πN n) → ∀ t : ℝ, 0 < t →
    HasDerivAt (scalar S f u) (scalar S g u t) t

end FormSlope

end Landau
