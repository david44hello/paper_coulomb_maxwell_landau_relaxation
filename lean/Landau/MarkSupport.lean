-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkLabels

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem mark_support {n : ℕ} {L : ℝ} {ψ : ℝ → ℝ} (hc : MarkCut L ψ)
    (x : Gas n) (J : Finset (Idx n)) (hp : maskWeight (fun s => ψ s ^ 2) J x ≠ 0) :
    (∀ i ∈ J, L < ‖x i‖^2) ∧ (∀ i ∉ J, ‖x i‖^2 < 2*L) ∧
    markEnergy J x ≤ markTail L x := by
  have hfactor : ∀ i : Idx n,
      (if i ∈ J then 1 - ψ (‖x i‖^2) ^ 2 else ψ (‖x i‖^2) ^ 2) ≠ 0 := by
    intro i hi
    apply hp
    unfold maskWeight
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact hi
  have hJ : ∀ i ∈ J, L < ‖x i‖^2 := by
    intro i hi
    by_contra h
    apply hfactor i
    simp [hi, hc.one _ (le_of_not_gt h)]
  have hJc : ∀ i ∉ J, ‖x i‖^2 < 2*L := by
    intro i hi
    by_contra h
    apply hfactor i
    simp [hi, hc.zero _ (le_of_not_gt h)]
  refine ⟨hJ, hJc, ?_⟩
  unfold markEnergy markTail
  calc
    (∑ i ∈ J, ‖x i‖ ^ 2) =
        ∑ i ∈ J, if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [if_pos (hJ i hi)]
    _ ≤ ∑ i, if L < ‖x i‖ ^ 2 then ‖x i‖ ^ 2 else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
      intro i _ _
      split
      · exact sq_nonneg _
      · exact le_rfl

end Landau
