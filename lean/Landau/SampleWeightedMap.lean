-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SampleDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sample

open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : ℕ → Ω → V} {f a b : V → ℝ} {δ r t : ℝ} {n : ℕ}

theorem weighted_inverse {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {p : A → B} {q : B → A}
    (hp : MeasurePreserving p μ ν) (hq : Measurable q)
    (hinv : ∀ᵐ x ∂μ, q (p x) = x)
    {g : B → ℝ≥0∞} (hg : Measurable g) :
    (ν.withDensity g).map q = μ.withDensity (g ∘ p) := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hq hs, withDensity_apply _ (hq hs), withDensity_apply _ hs,
    ← lintegral_indicator (hq hs), ← lintegral_indicator hs,
    ← hp.map_eq, lintegral_map (hg.indicator (hq hs)) hp.measurable]
  apply lintegral_congr_ae
  filter_upwards [hinv] with x hx
  by_cases hxs : x ∈ s <;> simp [Set.indicator, hx, hxs]

end Sample

end Landau
