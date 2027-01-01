-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FactorizationDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Factorization

variable {I : Type} [Fintype I] [DecidableEq I] {R b B : ℝ}
variable {u : (I → V) → ℝ} {S : Finset I}

theorem cube_size (hr : 0 < R) :
    0 < size R ∧ MeasurableSet (Peel.cube (I := I) R) ∧
    volume (Peel.cube (I := I) R) ≠ ⊤ ∧
    volume.real (Peel.cube (I := I) R) = size R ^ Fintype.card I := by
  have hball : Peel.cube (I := I) R = Metric.closedBall (0 : I → V) R := by
    ext x
    simp only [Peel.cube, Set.mem_setOf_eq, Metric.mem_closedBall,
      dist_zero_right, pi_norm_le_iff_of_nonneg hr.le]
  have hc : IsCompact (Peel.cube (I := I) R) := by
    rw [hball]
    exact isCompact_closedBall _ _
  have hpi : Peel.cube (I := I) R =
      Set.univ.pi (fun _ : I => Metric.closedBall (0 : V) R) := by
    ext x
    simp [Peel.cube, Set.mem_pi, Metric.mem_closedBall]
  refine ⟨?_, hc.measurableSet, hc.measure_lt_top.ne, ?_⟩
  · have hp : 0 < volume (Metric.ball (0 : V) R) :=
      Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hr⟩
    have hp' : 0 < volume (Metric.closedBall (0 : V) R) :=
      hp.trans_le (measure_mono Metric.ball_subset_closedBall)
    have hf : volume (Metric.closedBall (0 : V) R) ≠ ⊤ :=
      (isCompact_closedBall (0 : V) R).measure_lt_top.ne
    exact ENNReal.toReal_pos hp'.ne' hf
  · rw [hpi]
    change (Measure.pi (fun _ : I => (volume : Measure V))
      (Set.univ.pi (fun _ : I => Metric.closedBall (0 : V) R))).toReal =
      (volume (Metric.closedBall (0 : V) R)).toReal ^ Fintype.card I
    rw [Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_univ]

end Factorization

end Landau
