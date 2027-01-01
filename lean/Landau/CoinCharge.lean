-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkCoins
public import Landau.JacobianBound

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem coin_charge {n : ℕ} {L : ℝ} {ψ : ℝ → ℝ} (hc : MarkCut L ψ)
    (hl : 48 ≤ L) (x : Gas n) :
    (∑ J : Finset (Idx n), -(maskWeight (fun s => ψ s ^ 2) J x *
      log (maskWeight (fun s => ψ s ^ 2) J x))) ≤ markTail L x := by
  have hp : ∀ s : ℝ, ψ s ^ 2 ∈ Icc (0 : ℝ) 1 := by
    intro s
    obtain ⟨hs0, hs1⟩ := hc.between s
    refine ⟨sq_nonneg _, ?_⟩
    rw [pow_two]
    exact (mul_le_of_le_one_right hs0 hs1).trans hs1
  have hlog : log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [(mark_coins (fun s => ψ s ^ 2) hp x).2]
  unfold markTail
  refine Finset.sum_le_sum ?_
  intro i _
  by_cases hi : L < ‖x i‖ ^ 2
  · rw [if_pos hi]
    have hpi := hp (‖x i‖ ^ 2)
    exact (coin_cost hpi.1 hpi.2).trans (by linarith)
  · rw [if_neg hi, hc.one _ (le_of_not_gt hi)]
    simp

end Landau
