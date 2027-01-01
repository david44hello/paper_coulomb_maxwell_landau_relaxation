-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkSmooth

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem mark_tail_data {n : ℕ} (L : ℝ) (x : Gas n) (hx : x ∈ shell n) :
    markTail L x ∈ Icc (0 : ℝ) (3 * Count n) := by
  have he : energy x = 3 * Count n := hx.1
  constructor
  · unfold markTail
    refine Finset.sum_nonneg ?_
    intro i _
    split
    · exact sq_nonneg _
    · exact le_rfl
  · rw [← he]
    unfold markTail energy
    refine Finset.sum_le_sum ?_
    intro i _
    split
    · exact le_rfl
    · exact sq_nonneg _

private theorem mark_tail_sum_measurable {n : ℕ} (L : ℝ) (s : Finset (Idx n)) :
    Measurable (fun x : Gas n =>
      ∑ i ∈ s, if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact measurable_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hsq : Measurable (fun x : Gas n => ‖x i‖ ^ 2) := by
      fun_prop
    have hcut : MeasurableSet {x : Gas n | L < ‖x i‖ ^ 2} :=
      measurableSet_lt measurable_const hsq
    have ht : Measurable (fun x : Gas n =>
        if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0) :=
      Measurable.ite hcut hsq measurable_const
    exact ht.add ih

theorem mark_tail_integrable {n : ℕ} (L : ℝ) {F : Field n} (hf : Density (πN n) F) :
    Integrable (fun x => markTail L x * F x) (πN n) := by
  have hm : Measurable (markTail (n := n) L) :=
    mark_tail_sum_measurable L Finset.univ
  refine ((density_integrable hf).const_mul (3 * Count n)).mono'
    (hm.mul hf.meas).aestronglyMeasurable ?_
  filter_upwards [gas_shell n, hf.nonneg] with x hx hfx
  have ht := mark_tail_data L x hx
  change ‖markTail L x * F x‖ ≤ 3 * Count n * F x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1 hfx)]
  exact mul_le_mul_of_nonneg_right ht.2 hfx

theorem mark_tail_compare {n : ℕ} {L L' : ℝ} (hl : L' ≤ L) {F : Field n}
    (hf : Density (πN n) F) : markT L F ≤ markT L' F := by
  unfold markT
  apply integral_mono_ae (mark_tail_integrable L hf) (mark_tail_integrable L' hf)
  filter_upwards [hf.nonneg] with x hfx
  refine mul_le_mul_of_nonneg_right ?_ hfx
  unfold markTail
  refine Finset.sum_le_sum ?_
  intro i _
  by_cases hi : L < ‖x i‖ ^ 2
  · simp [hi, lt_of_le_of_lt hl hi]
  · rw [if_neg hi]
    split
    · exact sq_nonneg _
    · exact le_rfl

end Landau
