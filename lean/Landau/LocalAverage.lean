-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RowSmooth
public import Landau.AlignDiff

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

theorem smooth_chart_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ z ∂μ, ‖z‖ ≤ 1)
    {x : Row n} {L : List (Row n)} (hx : x ∈ rowSphere L) {g : Row n → ℝ}
    (F : Row n → E → ℝ)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (chartRow x ×ˢ univ))
    (he : ∀ y ∈ rowSphere L, g y = ∫ a, F y a ∂μ) :
    ContDiffWithinAt ℝ ∞ g (rowSphere L) x := by
  let K : Set E := Metric.closedBall 0 1
  have hk : IsCompact K := isCompact_closedBall _ _
  have hs : ∀ᵐ z ∂μ, z ∈ K := by simpa [K,Metric.mem_closedBall] using hμ
  have hf : ContDiffOn ℝ ∞ (Function.uncurry F) (chartRow x ×ˢ K) :=
    hF.mono (prod_mono (Subset.rfl) (subset_univ _))
  have hi : ContDiffOn ℝ ∞ (fun y => ∫ a in K, F y a ∂μ) (chartRow x) :=
    hf.parametric_integral (open_chartRow x) hk (Subset.rfl) (measure_ne_top _ _)
  have hc := (hi.contDiffAt ((open_chartRow x).mem_nhds (mem_chartRow hx.1))).contDiffWithinAt
    (s := rowSphere L)
  exact hc.congr_of_mem (fun y hy => by rw [he y hy,Measure.restrict_eq_self_of_ae_mem hs]) hx

theorem assembly_diff (C : Spectrum) :
    ContDiff ℝ ∞ (fun p : Row n × Row n × Row n => assemble C p.1 p.2.1 p.2.2) := by
  unfold assemble
  fun_prop

end Landau
