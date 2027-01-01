-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.WindowCharge
public import Landau.SharpEventCount
public import Landau.SharpTailZero

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

private lemma bad_measurable (n : ℕ) (L : ℝ) :
    MeasurableSet (bad n L) := by
  unfold bad
  apply measurableSet_lt measurable_const
  first
  | fun_prop
  | refine Finset.measurable_sum _ fun i _ => ?_
    have hi : Measurable (fun x : Gas n => ‖x i‖ ^ 2) := by
      fun_prop
    exact Measurable.ite (measurableSet_lt measurable_const hi) hi measurable_const

theorem hit_entropy (hgood : Good F) (hn : 100 ≤ Count n)
    (hr : scarce (hit n) (1/4)) (hm : 1/2 ≤ testMass F (hit n)) :
    1/16 ≤ h (πN n) F := by
  let b := 21 * Count n
  obtain ⟨_, hzero, havoid⟩ := no_remainder (L := b) F le_rfl
  have hB : MeasurableSet (bad n b) := bad_measurable n b
  have hA : MeasurableSet (hit n \ bad n b) :=
    (hit_bound n).1.diff hB
  have hae : (hit n \ bad n b) =ᵐ[πN n] hit n := by
    filter_upwards [havoid] with x hx
    exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
  have hmass : testMass F (hit n \ bad n b) = testMass F (hit n) := by
    unfold testMass
    rw [Measure.restrict_congr_set hae]
  have hscarce : scarce (hit n \ bad n b) (1/4) := by
    unfold scarce Measure.real
    rw [measure_congr hae]
    exact hr
  have he := event_entropy hgood hA hB (fun _ hx => hx.2) hscarce
  rw [hmass, hzero, sub_zero] at he
  have hdiv : 3 / Count n ≤ (3 : ℝ) / 100 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn
  linarith only [he, hm, hdiv]

end Sharp

end Landau
