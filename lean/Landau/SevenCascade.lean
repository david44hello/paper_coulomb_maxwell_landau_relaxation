-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SevenFirst

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau


theorem seven_fibers (step : RowStep) : SevenFiber := by
  intro C F hf S hs
  let A := toll S
  have ha : 0 ≤ A := toll_nonneg hs
  have hS : 0 < S := by linarith
  let T := Real.sqrt
  have hn : 4 ≤ 5 := by norm_num
  have hrow := (smooth_averages (@rowLaw_isometry) 5 hn C F hf.1).2
  have hfast := telescope_different C hf.1.continuous T (ψ₃ := displaced 0)
    (displaced_meas (A+A)) (displaced_meas A) (10/S) (10/S) (by
      filter_upwards [supported_rows 5 hn [] .nil] with u hu
      filter_upwards [supported_rows 5 hn [u] (.single hu)] with v hv
      have h := unweighted_row step (.pair hu hv) (assembly_smooth C hf.1 u v)
        (fun _ => hf.2.1 _) hs (le_refl 0)
      rw [zero_add] at h
      exact h) (by
      filter_upwards [supported_rows 5 hn [] .nil] with u hu
      exact unweighted_row step (.single hu) (hrow u hu) (positive_rowMean C hf u) hs ha)
  obtain ⟨h3,h2,_⟩ := (three_spheres 5 hn C).2 F hf
  rw [show 2*Count 5 = 14 by norm_num [Count]] at h2
  rw [show Count 5 = 7 by norm_num [Count]] at h3
  have h1 := first_seven step hf C hs (add_nonneg ha ha)
  rw [show A+A+toll S = 3*toll S by unfold A; ring] at h1
  refine hfast.trans ((add_le_add (add_le_add h1 (mul_le_mul_right h2 _))
    (mul_le_mul_right h3 _)).trans ?_)
  let B := displaced (3*toll S) (rowAverage C F)
  let D := fiberEnergy C (fun x => √(F x))
  let P := ENNReal.ofReal (10/S) * ENNReal.ofReal (rowAverage C F / C.u)
  let R := ENNReal.ofReal (10/S)
  have he : R*ENNReal.ofReal 21 + R*ENNReal.ofReal 14 + R*ENNReal.ofReal 7 =
      ENNReal.ofReal (420/S) := by
    unfold R
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  change B + R*(ENNReal.ofReal 21*D) + P + R*(ENNReal.ofReal 14*D) +
    R*(ENNReal.ofReal 7*D) ≤ B + ENNReal.ofReal (420/S)*D + P
  rw [← he,add_mul,add_mul]
  exact le_of_eq (by ring)

end Landau
