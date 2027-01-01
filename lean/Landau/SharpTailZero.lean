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

theorem no_remainder (F : Field n) (hl : 21 * Count n ≤ L) :
    tail F (L/7) = 0 ∧ badEntropy F L = 0 ∧ ∀ᵐ x ∂πN n, x ∉ bad n L := by
  have hc : 0 ≤ Count n := by
    unfold Count
    positivity
  have hL : 3 * Count n ≤ L := by linarith
  have hL7 : 3 * Count n ≤ L / 7 := by linarith
  have hcoord : ∀ᵐ x ∂πN n, ∀ i : Idx n, ‖x i‖ ^ 2 ≤ 3 * Count n := by
    filter_upwards [gas_shell n] with x hx
    intro i
    calc
      ‖x i‖ ^ 2 ≤ ∑ j : Idx n, ‖x j‖ ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)
      _ = 3 * Count n := hx.1
  have htail : ∀ᵐ x ∂πN n, ¬ L / 7 < ‖x 0‖ ^ 2 := by
    filter_upwards [hcoord] with x hx
    exact not_lt.mpr ((hx 0).trans hL7)
  have ht : (πN n) {x : Gas n | L / 7 < ‖x 0‖ ^ 2} = 0 := by
    simpa only [not_not] using (ae_iff.mp htail)
  have hbad : ∀ᵐ x ∂πN n, x ∉ bad n L := by
    filter_upwards [hcoord] with x hx
    have hsum : (∑ i : Idx n, if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (not_lt.mpr ((hx i).trans hL))
    change ¬ (3 / 2 * Count n <
      ∑ i : Idx n, if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0)
    rw [hsum]
    linarith
  have hb : (πN n) (bad n L) = 0 := by
    simpa only [not_not, Set.setOf_mem_eq] using (ae_iff.mp hbad)
  refine ⟨?_, ?_, hbad⟩
  · unfold tail
    rw [Measure.restrict_eq_zero.mpr ht, integral_zero_measure]
  · unfold badEntropy
    rw [Measure.restrict_eq_zero.mpr hb, integral_zero_measure, zero_div]

end Sharp

end Landau
