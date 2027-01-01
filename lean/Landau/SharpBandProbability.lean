-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

theorem band_probability (proj : Peel.ProjectionLaw) (hn : 4 ≤ n) :
    area n = ∫ v in band (Count n), bulkDensity n v := by
  classical
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hb : MeasurableSet (band (Count n)) := by
    change MeasurableSet ((fun v : V => ‖v‖ ^ 2) ⁻¹'
      Ico (2 * Count n) (2 * Count n + 5))
    have hsq : Continuous (fun v : V => ‖v‖ ^ 2) := by fun_prop
    exact measurableSet_Ico.preimage hsq.measurable
  let s : Set (Gas n) := {x | x 0 ∈ band (Count n)}
  have h0 : Measurable (fun x : Gas n => x 0) := measurable_pi_apply 0
  have hs : MeasurableSet s := hb.preimage h0
  let g : V → ℝ := (band (Count n)).indicator (fun _ => (1 : ℝ))
  have hg : Measurable g := measurable_const.indicator hb
  have he : (fun x : Gas n => g (x 0)) =
      s.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : x 0 ∈ band (Count n) <;>
      simp [g, s, Set.indicator, hx]
  have hi : Integrable (fun x : Gas n => g (x 0)) (πN n) := by
    rw [he]
    exact (integrable_const (1 : ℝ)).indicator hs
  have hp : (∫ x : Gas n, g (x 0) ∂πN n) =
      ∫ v : V, bulkDensity n v * g v :=
    singleton_projection proj hn 0 g hg hi
  have hmul : (fun v : V => bulkDensity n v * g v) =
      (band (Count n)).indicator (bulkDensity n) := by
    funext v
    by_cases hv : v ∈ band (Count n) <;>
      simp [g, Set.indicator, hv]
  rw [he, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one,
    hmul, integral_indicator hb] at hp
  exact hp

end Sharp

end Landau
