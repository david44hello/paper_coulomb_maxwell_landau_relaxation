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

private lemma window_cube_compact (hR : 0 ≤ R) :
    IsCompact (Peel.cube (I := I) R) := by
  have he : Peel.cube (I := I) R = Metric.closedBall (0 : I → V) R := by
    ext x
    simp only [Peel.cube, Set.mem_setOf_eq, Metric.mem_closedBall,
      dist_zero_right, pi_norm_le_iff_of_nonneg hR]
  rw [he]
  exact isCompact_closedBall _ _

theorem window_integrable (hu : Window R b B u) : Integrable u volume := by
  have hc := window_cube_compact (I := I) hu.positive.le
  have hi : Integrable ((Peel.cube (I := I) R).indicator (fun _ => B)) volume := by
    rw [integrable_indicator_iff hc.measurableSet]
    exact continuousOn_const.integrableOn_compact hc
  refine hi.mono' hu.meas.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
  intro x
  by_cases hx : x ∈ Peel.cube R
  · have hb := hu.bounded x hx
    have hn : 0 ≤ u x := hu.lower.le.trans hb.1
    rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg hn]
    exact hb.2
  · simp only [Set.indicator_of_notMem hx, hu.vanish x hx, norm_zero, le_refl]

end Factorization

end Landau
