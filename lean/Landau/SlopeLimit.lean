-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkovInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem slope_lower {E P : ℝ → ℝ} {s m : ℝ} {A : ℝ → ℝ} {v : ℝ} {B : ℝ≥0∞}
    (hm : 0 < m)
    (hleft : Tendsto (fun r => (P (s-r) - P s) / r) (𝓝[>] (0:ℝ)) (𝓝 v))
    (hright : Tendsto (fun r => (P s - P (s+r)) / r) (𝓝[>] (0:ℝ)) (𝓝 v))
    (hform : Tendsto (fun r => ENNReal.ofReal (A r / r)) (𝓝[>] (0:ℝ)) (𝓝 B))
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), P (s-r) - P s ≤ m*(E (s-r) - E s))
    (hr : ∀ᶠ r in 𝓝[>] (0:ℝ), 4*A r ≤ P s - P (s+r)) :
    ENNReal.ofReal (4/m)*B ≤ liminf (fun r => pastSlope E r s) (𝓝[>] (0:ℝ)) := by
  have hright' :
      Tendsto (fun r => ENNReal.ofReal ((P s - P (s+r)) / r / 4))
        (𝓝[>] (0:ℝ)) (𝓝 (ENNReal.ofReal (v / 4))) :=
    (ENNReal.continuous_ofReal.tendsto (v / 4)).comp (hright.div_const 4)
  have hB : B ≤ ENNReal.ofReal (v / 4) := by
    refine le_of_tendsto_of_tendsto hform hright' ?_
    filter_upwards [hr, self_mem_nhdsWithin] with r h hrpos
    have hr0 : 0 < r := hrpos
    apply ENNReal.ofReal_le_ofReal
    calc
      A r / r ≤ ((P s - P (s+r)) / 4) / r := by
        apply div_le_div_of_nonneg_right _ hr0.le
        apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).2
        rw [mul_comm]
        exact h
      _ = (P s - P (s+r)) / r / 4 := by ring
  have hleft' :
      Tendsto (fun r => ENNReal.ofReal ((P (s-r) - P s) / r / m))
        (𝓝[>] (0:ℝ)) (𝓝 (ENNReal.ofReal (v / m))) :=
    (ENNReal.continuous_ofReal.tendsto (v / m)).comp (hleft.div_const m)
  have hcomp :
      (fun r => ENNReal.ofReal ((P (s-r) - P s) / r / m)) ≤ᶠ[𝓝[>] (0:ℝ)]
        (fun r => pastSlope E r s) := by
    filter_upwards [hl, self_mem_nhdsWithin] with r h hrpos
    have hr0 : 0 < r := hrpos
    unfold pastSlope
    apply ENNReal.ofReal_le_ofReal
    calc
      (P (s-r) - P s) / r / m = (P (s-r) - P s) / m / r := by ring
      _ ≤ (E (s-r) - E s) / r := by
        apply div_le_div_of_nonneg_right _ hr0.le
        apply (div_le_iff₀ hm).2
        rw [mul_comm]
        exact h
  calc
    ENNReal.ofReal (4/m) * B ≤
        ENNReal.ofReal (4/m) * ENNReal.ofReal (v / 4) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = ENNReal.ofReal (v / m) := by
      rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 4 / m)]
      congr 1
      ring
    _ = liminf (fun r => ENNReal.ofReal ((P (s-r) - P s) / r / m))
        (𝓝[>] (0:ℝ)) := hleft'.liminf_eq.symm
    _ ≤ liminf (fun r => pastSlope E r s) (𝓝[>] (0:ℝ)) :=
      liminf_le_liminf hcomp

end Landau
