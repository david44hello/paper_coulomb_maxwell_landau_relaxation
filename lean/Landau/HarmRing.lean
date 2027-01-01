-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.HarmonicData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Harmonics
open SphereCalculus
variable {n k j : ℕ} {f g h p u : Field n} {x : Gas n} {a : ℝ}

theorem poly_mul (hh : ∀ {d r : ℕ} {p q : Field n},
    Hom n d p → Hom n r q → Hom n (d+r) (p*q))
    (hf : Poly n f) (hg : Poly n g) : Poly n (f*g) := by
  induction hf with
  | term hp =>
    induction hg with
    | term hq => exact Poly.term (hh hp hq)
    | add _ _ hleft hright =>
      rw [mul_add]
      exact Poly.add hleft hright
  | add _ _ hleft hright =>
    rw [add_mul]
    exact Poly.add hleft hright

end Harmonics

end Landau
