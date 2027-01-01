-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpDefs
public import Landau.ClusterBall

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

private lemma ball_volume_real {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball (0 : V) r) =
      volume.real (Metric.ball (0 : V) 1) * r ^ 3 := by
  have hdim : Module.finrank ℝ V = 3 := by
    simp [V]
  unfold Measure.real
  rw [Measure.addHaar_ball] <;> try positivity
  simp [hdim, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal (pow_nonneg hr.le 3), mul_comm]

private lemma annulus_eq_sdiff (b d : ℝ) :
    annulus b d =
      Metric.ball (0 : V) (√d) \ Metric.ball (0 : V) (√b) := by
  ext v
  simp only [annulus, Set.mem_setOf_eq, Set.mem_sdiff, Metric.mem_ball,
    dist_zero_right, Real.lt_sqrt (norm_nonneg v), not_lt, and_comm]

theorem annulus_measure {b d : ℝ} (hb : 0 < b) (hd : b ≤ d) :
    MeasurableSet (annulus b d) ∧ volume (annulus b d) ≠ ⊤ ∧
    volume.real (annulus b d) =
      volume.real (Metric.ball (0:V) 1) * ((√d)^3 - (√b)^3) := by
  have hdpos : 0 < d := lt_of_lt_of_le hb hd
  have hsub : Metric.ball (0 : V) (√b) ⊆ Metric.ball (0 : V) (√d) :=
    Metric.ball_subset_ball (Real.sqrt_le_sqrt hd)
  have hmb : MeasurableSet (Metric.ball (0 : V) (√b)) :=
    Metric.isOpen_ball.measurableSet
  have hmd : MeasurableSet (Metric.ball (0 : V) (√d)) :=
    Metric.isOpen_ball.measurableSet
  have hfin : volume (Metric.ball (0 : V) (√d)) < ⊤ :=
    lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : V) (√d)).measure_lt_top
  have hsmall : volume (Metric.ball (0 : V) (√b)) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hsub) hfin).ne
  have houter : annulus b d ⊆ Metric.ball (0 : V) (√d) := by
    rw [annulus_eq_sdiff]
    exact fun _ hv => hv.1
  refine ⟨?_, (lt_of_le_of_lt (measure_mono houter) hfin).ne, ?_⟩
  · rw [annulus_eq_sdiff]
    exact hmd.inter hmb.compl
  · have hdiff :
        volume.real (Metric.ball (0 : V) (√d) \ Metric.ball (0 : V) (√b)) =
          volume.real (Metric.ball (0 : V) (√d)) -
            volume.real (Metric.ball (0 : V) (√b)) := by
      unfold Measure.real
      rw [measure_sdiff hsub hmb.nullMeasurableSet hsmall,
        ENNReal.toReal_sub_of_le (measure_mono hsub) hfin.ne]
    rw [annulus_eq_sdiff, hdiff,
      ball_volume_real (Real.sqrt_pos.2 hdpos),
      ball_volume_real (Real.sqrt_pos.2 hb), mul_sub]

end Sharp

end Landau
