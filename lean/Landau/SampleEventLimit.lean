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

theorem event_probability {E : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (E n))
    (he : ∀ᵐ w ∂P, ∀ᶠ n : ℕ in atTop, w ∈ E n) :
    Tendsto (fun n => P.real (E n)) atTop (𝓝 1) := by
  have hlim :
      Tendsto (fun n => ∫ w, (E n).indicator (fun _ => (1 : ℝ)) w ∂P)
        atTop (𝓝 (∫ _ : Ω, (1 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ : Ω => (1 : ℝ)) ?_ (integrable_const _) ?_ ?_
    · intro n
      exact (measurable_const.indicator (hm n)).aestronglyMeasurable
    · intro n
      filter_upwards with w
      by_cases hw : w ∈ E n <;> simp [hw]
    · filter_upwards [he] with w hw
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hw] with n hn
      simp [hn]
  have hprob (n : ℕ) :
      (∫ w, (E n).indicator (fun _ => (1 : ℝ)) w ∂P) = P.real (E n) := by
    rw [integral_indicator_const _ (hm n), smul_eq_mul, mul_one]
  simpa only [hprob, integral_const, probReal_univ, smul_eq_mul, mul_one] using hlim

end Sample

end Landau
