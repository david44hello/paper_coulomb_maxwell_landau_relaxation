-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkLabels

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem average_mark_tail {n : ℕ} {F : Field n} (hf : Good F) (L : ℝ) :
    (∫ x, markTail L x * F x ∂πN n) = Count n * tail F L := by
  have hsq (i : Idx n) : Measurable (fun x : Gas n => ‖x i‖ ^ 2) := by
    fun_prop
  have hset (i : Idx n) : MeasurableSet {x : Gas n | L < ‖x i‖ ^ 2} :=
    measurableSet_lt measurable_const (hsq i)
  have hind (i : Idx n) : markCost L F i =
      {x : Gas n | L < ‖x i‖ ^ 2}.indicator
        (fun x => ‖x i‖ ^ 2 * F x) := by
    funext x
    by_cases hx : L < ‖x i‖ ^ 2 <;>
      simp [markCost, Set.indicator, hx]
  have hmeas (i : Idx n) : Measurable (markCost L F i) := by
    rw [hind i]
    exact ((hsq i).mul hf.1.meas).indicator (hset i)
  have hint (i : Idx n) : Integrable (markCost L F i) (πN n) := by
    refine ((density_integrable hf.1).const_mul (3 * Count n)).mono'
      (hmeas i).aestronglyMeasurable ?_
    filter_upwards [gas_shell n, hf.1.nonneg] with x hx hfx
    have hle : ‖x i‖ ^ 2 ≤ 3 * Count n := by
      rw [← hx.1]
      unfold energy
      exact Finset.single_le_sum (f := fun j : Idx n => ‖x j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    change ‖markCost L F i x‖ ≤ 3 * Count n * F x
    unfold markCost
    split_ifs
    · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hfx)]
      exact mul_le_mul_of_nonneg_right hle hfx
    · rw [norm_zero]
      exact mul_nonneg ((sq_nonneg _).trans hle) hfx
  have havg (i : Idx n) :
      (∫ x, markCost L F i x ∂πN n) = tail F L := by
    have hp := gas_permute (Equiv.swap (0 : Idx n) i)
    calc
      (∫ x, markCost L F i x ∂πN n) =
          ∫ x, markCost L F 0 (x ∘ Equiv.swap (0 : Idx n) i) ∂πN n := by
        apply integral_congr_ae
        filter_upwards [hf.2.1 (Equiv.swap (0 : Idx n) i)] with x hx
        simp only [markCost, Function.comp_apply, Equiv.swap_apply_left, hx]
      _ = ∫ x, markCost L F 0 x
          ∂(πN n).map (fun v : Gas n => v ∘ Equiv.swap (0 : Idx n) i) := by
        exact (integral_map hp.measurable.aemeasurable
          (hmeas 0).aestronglyMeasurable).symm
      _ = ∫ x, markCost L F 0 x ∂πN n := by
        rw [hp.map_eq]
      _ = tail F L := by
        unfold tail
        rw [hind 0, integral_indicator (hset 0)]
  calc
    (∫ x, markTail L x * F x ∂πN n) =
        ∫ x, ∑ i : Idx n, markCost L F i x ∂πN n := by
      apply integral_congr_ae
      filter_upwards with x
      change markTail L x * F x = ∑ i : Idx n, markCost L F i x
      rw [markTail, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro i _
      by_cases hi : L < ‖x i‖ ^ 2 <;> simp [markCost, hi]
    _ = ∑ i : Idx n, ∫ x, markCost L F i x ∂πN n := by
      rw [integral_finsetSum]
      exact fun i _ => hint i
    _ = ∑ _i : Idx n, tail F L :=
      Finset.sum_congr rfl (fun i _ => havg i)
    _ = Count n * tail F L := by
      simp [Idx, Count, nsmul_eq_mul]

end Landau
