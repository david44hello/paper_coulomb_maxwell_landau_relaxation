-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SquareFields

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma sum_single_gas {n : ℕ} (i : Idx n) (v : V) :
    (∑ r, (Pi.single i v : Gas n) r) = v := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hr
    simp [Pi.single_eq_of_ne hr]
  · simp

private lemma sum_inner_single_gas {n : ℕ} (x : Gas n) (i : Idx n) (v : V) :
    (∑ r, inner ℝ (x r) ((Pi.single i v : Gas n) r)) =
      inner ℝ (x i) v := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hr
    simp [Pi.single_eq_of_ne hr]
  · simp

private lemma inner_cross_self (a v : V) :
    inner ℝ v (cross a v) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  change inner ℝ (v 0) (a 1 * v 2 - a 2 * v 1) +
    inner ℝ (v 1) (a 2 * v 0 - a 0 * v 2) +
    inner ℝ (v 2) (a 0 * v 1 - a 1 * v 0) = 0
  simp only [Real.inner_apply]
  ring

theorem direction_tangent {n : ℕ} (i j : Idx n) (k : Fin 3) (x : Gas n) :
    Tangent x (pairDirection i j k x) := by
  constructor
  · simp only [pairDirection, pushPair, Pi.sub_apply, Finset.sum_sub_distrib,
      sum_single_gas, sub_self]
  · simp only [pairDirection, pushPair, Pi.sub_apply, inner_sub_right,
      Finset.sum_sub_distrib, sum_inner_single_gas]
    rw [← inner_sub_left]
    exact inner_cross_self (axis k) (x i - x j)

end Landau
