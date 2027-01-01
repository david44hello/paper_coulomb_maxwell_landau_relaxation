-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkLabels

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private theorem mark_sum_meas {n : ℕ} (s : Finset (Idx n))
    (f : Idx n → Gas n → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

private theorem mark_prod_meas {n : ℕ} (s : Finset (Idx n))
    (f : Idx n → Gas n → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact measurable_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

theorem mark_meas {n : ℕ} {L : ℝ} {ψ : ℝ → ℝ} (hc : MarkCut L ψ)
    {F : Field n} (hf : Measurable F) (J : Finset (Idx n)) :
    Measurable (sector F (fun s => ψ s ^ 2) J) ∧ Measurable (markTail (n := n) L) ∧
    MeasurableSet (bad n L) := by
  have hsq (i : Idx n) : Measurable (fun x : Gas n => ‖x i‖ ^ 2) := by
    apply Continuous.measurable
    fun_prop
  have hψ (i : Idx n) : Measurable (fun x : Gas n => ψ (‖x i‖ ^ 2) ^ 2) := by
    have hcont : Continuous ψ := hc.smooth.continuous
    apply Continuous.measurable
    fun_prop
  have hw : Measurable (maskWeight (fun s => ψ s ^ 2) J) := by
    unfold maskWeight
    apply mark_prod_meas
    intro i
    by_cases hi : i ∈ J
    · simp only [if_pos hi]
      exact measurable_const.sub (hψ i)
    · simp only [if_neg hi]
      exact hψ i
  have he : Measurable (markEnergy J) := by
    exact mark_sum_meas J (fun i x => ‖x i‖ ^ 2) hsq
  have ha : MeasurableSet (admissible J) := by
    unfold admissible
    exact measurableSet_le he measurable_const
  have ht : Measurable (markTail (n := n) L) := by
    unfold markTail
    apply mark_sum_meas
    intro i
    exact Measurable.ite (measurableSet_lt measurable_const (hsq i))
      (hsq i) measurable_const
  refine ⟨?_, ht, ?_⟩
  · unfold sector
    exact (hf.mul hw).indicator ha
  · change MeasurableSet {x : Gas n | 3 / 2 * Count n < markTail L x}
    exact measurableSet_lt measurable_const ht

end Landau
