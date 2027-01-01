-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Shell

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

def normalizer (f : Field n) (ε : ℝ) :=
  ∫ x, (f x)^2 + ε ∂πN n

def regularDensity (f : Field n) (ε : ℝ) : Field n :=
  fun x => ((f x)^2 + ε) / normalizer f ε

def smoothLSI (C : ℝ) : Prop :=
  ∀ (m : ℕ), 4 ≤ m → ∀ f : Field m, ContDiff ℝ ∞ f →
    (∀ x, 0 < f x) → Density (πN m) (fun x => f x ^ 2) →
    entropy (fun x => f x ^ 2) ≤ ENNReal.ofReal C * cost 0 (rotation f)

def smoothSeven (C R : ℝ) : Prop :=
  ∀ f : Field 5, ContDiff ℝ ∞ f → (∀ x, 0 < f x) →
    Density (πN 5) (fun x => f x ^ 2) →
    ∀ d : ℝ, 0 ≤ d → cost 0 (rotation f) ≤ ENNReal.ofReal d →
    7 * entropy (n := 5) (fun x => f x ^ 2) ≤ ENNReal.ofReal (C * log (1+d) + R)

end Landau
