-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Tensor

variable {n : ℕ} {f : V → ℝ} {g : V → V} {R : ℝ} {φ : Field n}

theorem local_test_mul {u : Field n} (hu : ∀ R : ℝ,
    MemLp u 2 ((flatVol n).restrict (Metric.ball (0:Gas n) R)))
    (hc : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x => u x * φ x) (flatVol n) := by
  have hK : IsCompact (tsupport φ) := hs
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : Gas n)
  have hφ : MemLp φ 2 (volume : Measure (Gas n)) := by
    apply hc.memLp_of_hasCompactSupport
    exact hs
  change MemLp φ 2 (flatVol n) at hφ
  have hφr : MemLp φ 2 ((flatVol n).restrict (Metric.ball (0 : Gas n) r)) :=
    hφ.mono_measure Measure.restrict_le_self
  have hint : IntegrableOn (fun x => u x * φ x)
      (Metric.ball (0 : Gas n) r) (flatVol n) :=
    (hu r).integrable_mul hφr
  have heq : (Metric.ball (0 : Gas n) r).indicator (fun x => u x * φ x) =
      (fun x => u x * φ x) := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : Gas n) r
    · exact Set.indicator_of_mem hx _
    · have hz : φ x = 0 := by
        by_contra hne
        exact hx (hr (subset_closure (show x ∈ Function.support φ from hne)))
      rw [Set.indicator_of_notMem hx, hz, mul_zero]
  rw [← heq]
  exact (integrable_indicator_iff measurableSet_ball).2 hint

end Tensor

end Landau
