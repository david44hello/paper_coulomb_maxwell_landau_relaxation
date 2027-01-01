-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpBandVolume

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

theorem combine_rows {q : Idx n → Field n} {C : ℝ}
    (hi : ∀ j, Integrable (q j) (πN n)) (hn : 100 ≤ Count n)
    (hb : ∀ x, energy x = 3 * Count n → ∀ j,
      q j x ≤ C * ‖x j‖^2 * (band (Count n)).indicator (fun _ => (1:ℝ)) (x 0)) :
    (∑ j, ∫ x, q j x ∂πN n) ≤ C * (3 * Count n) * area n := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hband : MeasurableSet (band (Count n)) := by
    exact (annulus_measure (b := 2 * Count n) (d := 2 * Count n + 5)
      (by linarith) (by linarith)).1
  let s : Set (Gas n) := {x | x 0 ∈ band (Count n)}
  have hs : MeasurableSet s := by
    have h0 : Measurable (fun x : Gas n => x 0) := measurable_pi_apply _
    exact h0 hband
  let K : ℝ := C * (3 * Count n)
  have hK : Integrable (s.indicator (fun _ => K)) (πN n) :=
    (integrable_const K).indicator hs
  have hsum : Integrable (fun x => ∑ j, q j x) (πN n) := by
    apply integrable_finsetSum
    intro j _
    exact hi j
  calc
    (∑ j, ∫ x, q j x ∂πN n) = ∫ x, ∑ j, q j x ∂πN n := by
      symm
      apply integral_finsetSum
      intro j _
      exact hi j
    _ ≤ ∫ x, s.indicator (fun _ => K) x ∂πN n := by
      refine integral_mono_ae hsum hK ?_
      filter_upwards [gas_shell n] with x hx
      change (∑ j, q j x) ≤ s.indicator (fun _ => K) x
      have he : (∑ j, ‖x j‖ ^ 2) = 3 * Count n := hx.1
      calc
        (∑ j, q j x) ≤
            ∑ j, C * ‖x j‖^2 *
              (band (Count n)).indicator (fun _ => (1:ℝ)) (x 0) :=
          Finset.sum_le_sum (fun j _ => hb x hx.1 j)
        _ = s.indicator (fun _ => K) x := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, he]
          by_cases h : x 0 ∈ band (Count n)
          · simp [s, K, Set.indicator, h]
          · simp [s, K, Set.indicator, h]
    _ = C * (3 * Count n) * area n := by
      rw [integral_indicator hs, setIntegral_const, smul_eq_mul]
      exact mul_comm ((πN n).real s) K

end Sharp

end Landau
