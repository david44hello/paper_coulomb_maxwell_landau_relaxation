-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CorePassage
public import Landau.WeakCore

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace ClosureForm

variable {n : ℕ}

/-- Weighted bilinear expression with no normalization constants. -/
def interaction (Y : Directions n) (w : Coeffs n) (f h : Field n) :=
  ∑ i, ∑ j, ∑ k, ∫ x, w i j x * along (Y i j k) f x * along (Y i j k) h x ∂πN n

/-- Approximation of a one-variable function and its derivative on a compact interval. -/
def ProfileApprox (φ : ℝ → ℝ) (M : ℝ) (ψ : ℕ → ℝ → ℝ) : Prop :=
  (∀ j, ContDiff ℝ ∞ (ψ j)) ∧
  TendstoUniformlyOn ψ φ atTop (Icc 0 M) ∧
  TendstoUniformlyOn (fun j => deriv (ψ j)) (deriv φ) atTop (Icc 0 M)

end ClosureForm

end Landau
