-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SquareFields

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem radial_smooth {n : ℕ} {φ : ℝ → ℝ} (hc : ContDiff ℝ 2 φ) :
    ContDiff ℝ 2 (radial (n := n) φ) := by
  have hterm (i : Idx n) :
      ContDiff ℝ 2 (fun x : Gas n => φ (‖x i‖ ^ 2)) := by
    have hi : ContDiff ℝ 2 (fun x : Gas n => x i) := by
      fun_prop
    exact hc.comp (hi.norm_sq (𝕜 := ℝ))
  have hsum (s : Finset (Idx n)) :
      ContDiff ℝ 2 (fun x : Gas n => ∑ i ∈ s, φ (‖x i‖ ^ 2)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact contDiff_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hterm i).add ih
  unfold radial
  simp only [div_eq_mul_inv]
  exact (hsum Finset.univ).mul contDiff_const

end Landau
