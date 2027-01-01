-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}
open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

theorem kernel_image_integrable {s : Set V} (hs : IsCompact s)
    (p : V → ℝ) (hp : Measurable p) {C : ℝ} (hb : ∀ x, p x ∈ Icc (0:ℝ) C)
    (h0 : ∀ x ∉ s, p x = 0) :
    Integrable p volume := by
  have hC : Integrable (s.indicator (fun _ : V => C)) volume := by
    rw [integrable_indicator_iff hs.measurableSet]
    exact continuousOn_const.integrableOn_compact hs
  refine hC.mono' hp.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    exact (hb x).2
  · simp [Set.indicator_of_notMem hx, h0 x hx]

end Cluster

end Landau
