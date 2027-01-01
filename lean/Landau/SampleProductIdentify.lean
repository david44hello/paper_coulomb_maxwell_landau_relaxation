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
open MeasureTheory.Measure

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : ℕ → Ω → V} {f a b : V → ℝ} {δ r t : ℝ} {n : ℕ}

theorem recover_product {ν : Measure Parameters} [SigmaFinite ν]
    (ρ : Parameters → ℝ≥0∞) (hm : Measurable ρ)
    (h : (sampleLaw n maxwellian).map
       (fun x => (sampleStats x,gasRadial x)) =
       (ν.prod (πN n)).withDensity (fun p => ρ p.1)) :
    (sampleLaw n maxwellian).map (fun x => (sampleStats x,gasRadial x)) =
      (statsLaw n maxwellian).prod (πN n) := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hr : Measurable (gasRadial (n := n)) := by
    unfold gasRadial energy center
    fun_prop
  have hj : Measurable (fun x : Gas n => (sampleStats x, gasRadial x)) :=
    (stats_measurable n).prodMk hr
  have hp : (sampleLaw n maxwellian).map
      (fun x => (sampleStats x, gasRadial x)) =
      (ν.withDensity ρ).prod (πN n) := by
    rw [prod_withDensity_left hm]
    exact h
  have hs : statsLaw n maxwellian = ν.withDensity ρ := by
    calc
      statsLaw n maxwellian =
          ((sampleLaw n maxwellian).map
            (fun x => (sampleStats x, gasRadial x))).map Prod.fst := by
              exact (Measure.map_map measurable_fst hj).symm
      _ = ((ν.withDensity ρ).prod (πN n)).map Prod.fst := by rw [hp]
      _ = ν.withDensity ρ := by simp [map_fst_prod]
  rw [hp, hs]

end Sample

end Landau
