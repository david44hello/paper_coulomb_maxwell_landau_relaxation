-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.EigenInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem mixed_coordinate {n : ℕ} (x : Gas n) (a : V) (i : Idx n) (k : Fin 3) :
    mixed x (Pi.single i (EuclideanSpace.single k 1)) a a =
      ((2:ℝ) • axproj a x) i k := by
  unfold mixed
  rw [Finset.sum_eq_single i]
  · simp [axproj, EuclideanSpace.inner_single_right] <;> ring
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

end Landau
