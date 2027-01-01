-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkLabels

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem mark_prob {n : ℕ} {L : ℝ} {ψ : ℝ → ℝ} (hc : MarkCut L ψ)
    (x : Gas n) (J : Finset (Idx n)) :
    maskWeight (fun s => ψ s ^ 2) J x ∈ Icc (0:ℝ) 1 := by
  let f : Idx n → ℝ := fun i =>
    if i ∈ J then 1 - ψ (‖x i‖ ^ 2) ^ 2 else ψ (‖x i‖ ^ 2) ^ 2
  have h : ∀ i : Idx n, f i ∈ Icc (0 : ℝ) 1 := by
    intro i
    obtain ⟨h0, h1⟩ := hc.between (‖x i‖ ^ 2)
    have hn := sq_nonneg (ψ (‖x i‖ ^ 2))
    have hs : ψ (‖x i‖ ^ 2) ^ 2 ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_left h1 h0]
    dsimp only [f]
    split
    · exact ⟨sub_nonneg.mpr hs, sub_le_self _ hn⟩
    · exact ⟨hn, hs⟩
  have hprod : ∀ s : Finset (Idx n), (∏ i ∈ s, f i) ∈ Icc (0 : ℝ) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Set.mem_Icc]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      refine ⟨mul_nonneg (h i).1 ih.1, ?_⟩
      calc
        f i * (∏ j ∈ s, f j) ≤ 1 * (∏ j ∈ s, f j) :=
          mul_le_mul_of_nonneg_right (h i).2 ih.1
        _ ≤ 1 := by simpa only [one_mul] using ih.2
  exact hprod Finset.univ

end Landau
