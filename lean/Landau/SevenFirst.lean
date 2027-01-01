-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RowStam

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Apply the logarithmic bound without any collinearity loss on
the last two spheres. -/
theorem unweighted_row (step : RowStep) {L : List (Row 5)} (hl : FrameList L)
    {g : Row 5 → ℝ} (hg : RowSmooth L g) (hp : ∀ x, 0 < g x)
    {S c : ℝ} (hs : 1 ≤ S) (hc : 0 ≤ c) :
    (∫⁻ x, displaced c (g x) ∂rowLaw L) ≤
      displaced (c+toll S) (∫ x, g x ∂rowLaw L) +
      ENNReal.ofReal (10/S) * ∫⁻ x, rowSlope L x (fun y => √(g y)) ∂rowLaw L := by
  have h := step hl hg hp rfl hs hc (u := 1) (P := 0) zero_lt_one le_rfl le_rfl (by simp)
  simpa using h

theorem first_seven (step : RowStep) {F : Field 5} (hf : positiveSmooth F)
    (C : Spectrum) {S c : ℝ} (hs : 1 ≤ S) (hc : 0 ≤ c) :
    oneRow (fun u => displaced c (rowMeanOne C F u)) ≤
      displaced (c+toll S) (rowAverage C F) +
      ENNReal.ofReal (10/S) * (ENNReal.ofReal 21 * fiberEnergy C (fun x => √(F x))) +
      ENNReal.ofReal (10/S) * ENNReal.ofReal (rowAverage C F / C.u) := by
  have hreg := first_regular (by norm_num : 4 ≤ 5) C hf
  have hi := row_of_smooth supported_rows (by norm_num) .nil hreg.2.continuousOn
  have hq := mean_all_rows supported_rows (by norm_num) C hf
  have hp := positive_rowMeanOne C hf
  have := row_probability ([] : List (Row 5))
  have hq0 := (positive_integral hi hp).trans_eq hq
  have hu := (spectrum_bounds C).2.2.1
  have hu' : C.u ≤ 1 := by linarith [(spectrum_bounds C).2.2.2.1]
  have h := step .nil hreg hp hq hs hc hu hu'
    (div_nonneg hq0.le hu.le) (le_add_of_nonneg_left hq0.le)
  have h1 := ((three_spheres 5 (by norm_num) C).2 F hf).2.2
  rw [show 3*Count 5 = 21 by norm_num [Count]] at h1
  exact h.trans (add_le_add (add_le_add le_rfl (mul_le_mul_right h1 _)) le_rfl)

def SevenFiber : Prop :=
  ∀ C : Spectrum, ∀ F : Field 5, positiveSmooth F → ∀ S : ℝ, 1 ≤ S →
    three (fun u v w => displaced 0 (F (assemble C u v w))) ≤
      displaced (3*toll S) (rowAverage C F) +
      ENNReal.ofReal (420/S) * fiberEnergy C (fun x => √(F x)) +
      ENNReal.ofReal (10/S) * ENNReal.ofReal (rowAverage C F / C.u)

end Landau
