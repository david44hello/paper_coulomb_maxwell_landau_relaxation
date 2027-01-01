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

theorem radial_second (x : Gas n)
    (hf : fderiv ℝ f x x = (k:ℝ) * f x)
    (hh : fderiv ℝ (slopeAt f x) x x = ((k-1 : ℕ):ℝ) * slopeAt f x x) :
    secondAlong f x x = (k:ℝ) * ((k:ℝ)-1) * f x := by
  have hs : slopeAt f x x = (k:ℝ) * f x := hf
  have key : secondAlong f x x = ((k-1 : ℕ):ℝ) * slopeAt f x x := hh
  rw [key, hs]
  clear key hs hh hf
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring

end Harmonics

end Landau
