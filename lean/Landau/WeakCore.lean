-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SquareFields

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

def weakSquare (Y : Directions n) (w : Coeffs n) (a b : ℝ) (f g : Field n) : Prop :=
  Continuous g ∧ ∀ u : Field n, ContDiff ℝ 1 u →
    (∫ x, g x * u x ∂πN n) = -(a*b) *
      ∑ i, ∑ j, ∑ k, ∫ x, w i j x * along (Y i j k) f x * along (Y i j k) u x ∂πN n

def SkewOne (Y : Directions n) : Prop :=
  ∀ u v : Field n, ContDiff ℝ 1 u → ContDiff ℝ 1 v →
    ∀ i j k, (∫ x, along (Y i j k) u x * v x ∂πN n) =
      -(∫ x, u x * along (Y i j k) v x ∂πN n)

end Landau
