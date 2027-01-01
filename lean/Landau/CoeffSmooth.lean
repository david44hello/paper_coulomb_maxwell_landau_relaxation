-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SquareFields

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem coeff_smooth {n : ℕ} (γ : ℝ) {ε : ℝ} (he : 0 < ε) (i j : Idx n) :
    ContDiff ℝ ∞ (softCoeff γ ε i j) ∧ ∀ x, 0 < softCoeff γ ε i j x := by
  have hproj (a : Idx n) : ContDiff ℝ ∞ (fun x : Gas n => x a) :=
    (ContinuousLinearMap.proj a : Gas n →L[ℝ] V).contDiff
  have hdiff : ContDiff ℝ ∞ (fun x : Gas n => x i - x j) :=
    (hproj i).sub (hproj j)
  have hsq : ContDiff ℝ ∞ (fun x : Gas n => ‖x i - x j‖ ^ 2) := by
    first
    | exact hdiff.norm_sq (𝕜 := ℝ)
    | simp only [← real_inner_self_eq_norm_sq]
      apply ContDiff.inner <;> exact hdiff
  have hbase : ContDiff ℝ ∞ (fun x : Gas n => ‖x i - x j‖ ^ 2 + ε) :=
    hsq.add contDiff_const
  have hpos (x : Gas n) : 0 < ‖x i - x j‖ ^ 2 + ε :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) he
  unfold softCoeff
  constructor
  · exact hbase.rpow contDiff_const (fun x => (hpos x).ne')
  · intro x
    exact Real.rpow_pos_of_pos (hpos x) _

end Landau
