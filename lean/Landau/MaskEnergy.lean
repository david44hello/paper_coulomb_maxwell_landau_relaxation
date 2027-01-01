-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference
public import Landau.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem marker_count {n : ℕ} (x : Gas n) (hx : x ∈ shell n)
    {L : ℝ} (hl : 48 ≤ L) (J : Finset (Idx n))
    (hj : ∀ i ∈ J, L < ‖x i‖^2)
    (hgood : ∑ i ∈ J, ‖x i‖^2 ≤ 3 * Count n / 2) :
    (J.card : ℝ) ≤ Count n / 32 ∧
    (∑ i ∈ J, ‖x i‖^2) ≤ ∑ i, if L < ‖x i‖^2 then ‖x i‖^2 else 0 := by
  constructor
  · have hsum : (∑ _i ∈ J, (48 : ℝ)) ≤ ∑ i ∈ J, ‖x i‖^2 :=
      Finset.sum_le_sum fun i hi => hl.trans (hj i hi).le
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    linarith only [hsum, hgood]
  · calc
      (∑ i ∈ J, ‖x i‖^2) =
          ∑ i ∈ J, if L < ‖x i‖^2 then ‖x i‖^2 else 0 := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [if_pos (hj i hi)]
      _ ≤ ∑ i, if L < ‖x i‖^2 then ‖x i‖^2 else 0 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) ?_
            intro i _ _
            split
            · exact sq_nonneg _
            · exact le_rfl

theorem very_slow_count {n : ℕ} (x : Gas n) (hx : x ∈ shell n)
    {L : ℝ} (hl : 48 ≤ L) :
    3 * Count n / 4 ≤
      ((Finset.univ.filter (fun i => ‖x i‖^2 ≤ L/4)).card : ℝ) := by
  have he : (∑ i, ‖x i‖^2) = 3 * Count n := hx.1
  have hcard : ((Finset.univ : Finset (Idx n)).card : ℝ) = Count n := by
    simp [Idx, Count]
  have hsum : (∑ _i : Idx n, (12 : ℝ)) ≤
      ∑ i, ((if ‖x i‖^2 ≤ L/4 then (12 : ℝ) else 0) + ‖x i‖^2) := by
    refine Finset.sum_le_sum ?_
    intro i _
    split
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · rename_i hi
      linarith only [hl, hi]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, he] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  linarith only [hsum]

end Landau
