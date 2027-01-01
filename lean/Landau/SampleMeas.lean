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

theorem accepted_meas (n : ℕ) (hm : Measurable a) (hb : Measurable b) (δ r t : ℝ) :
    MeasurableSet (accepted n a b δ r t) := by
  have he (g : V → ℝ) (hg : Measurable g) :
      Measurable (empirical (n := n) g) := by
    have hcoord (i : Idx n) : Measurable (fun x : Gas n => g (x i)) := by
      have hi : Measurable (fun x : Gas n => x i) := measurable_pi_apply i
      exact hg.comp hi
    have hsum (s : Finset (Idx n)) :
        Measurable (fun x : Gas n => ∑ i ∈ s, g (x i)) := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact measurable_const
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact (hcoord i).add ih
    unfold empirical
    exact (hsum Finset.univ).div measurable_const
  have hw : MeasurableSet (tempWindow δ) := by
    have h₁ : Continuous (fun z : Parameters => ‖z.1‖) :=
      continuous_fst.norm
    have h₂ : Continuous (fun z : Parameters => |z.2 - 1|) :=
      (continuous_snd.sub continuous_const).abs
    change MeasurableSet
      ({z : Parameters | ‖z.1‖ ≤ δ} ∩ {z : Parameters | |z.2 - 1| ≤ δ})
    exact (measurableSet_le h₁.measurable measurable_const).inter
      (measurableSet_le h₂.measurable measurable_const)
  change MeasurableSet ((sampleStats (n := n) ⁻¹' tempWindow δ) ∩
    ({v : Gas n | r ≤ empirical a v} ∩ {v : Gas n | empirical b v ≤ t}))
  exact (hw.preimage (stats_measurable n)).inter
    ((measurableSet_le measurable_const (he a hm)).inter
      (measurableSet_le (he b hb) measurable_const))

end Sample

end Landau
