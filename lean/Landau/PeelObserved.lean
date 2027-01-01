-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelBulk
public import Landau.MarkCoins
public import Landau.MarkSupport

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Peel

open scoped ContDiff
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ} {p : Family n}


theorem mask_total (hc : MarkCut L ψ) (x : Gas n) :
    (∑ J, maskWeight (fun s => ψ s ^ 2) J x) = 1 := by
  refine (mark_coins _ ?_ x).1
  intro s
  obtain ⟨h0,h1⟩ := hc.between s
  exact ⟨sq_nonneg _,by nlinarith⟩

theorem observed_total (hc : MarkCut L ψ) (u : Field n) (x : Gas n) :
    (∑ J, markEnergy J x * bulk u ψ J x) ≤ markTail L x * squareData u x := by
  calc
    _ ≤ ∑ J, (markTail L x * squareData u x) * maskWeight (fun s => ψ s ^ 2) J x := by
      apply Finset.sum_le_sum
      intro J _
      have hp := (mark_prob hc x J).1
      have hn : 0 ≤ markTail L x := by
        exact Finset.sum_nonneg fun _ _ => by split <;> positivity
      have hu : 0 ≤ squareData u x := sq_nonneg _
      by_cases ha : x ∈ admissible J
      · rw [bulk, sector, Set.indicator_of_mem ha, mul_assoc]
        rcases hp.eq_or_lt with h|h
        · rw [← h]; simp
        exact mul_le_mul_of_nonneg_right (mark_support hc x J h.ne').2.2 (mul_nonneg hu hp)
      rw [bulk,sector, Set.indicator_of_notMem ha, mul_zero]
      exact mul_nonneg (mul_nonneg hn hu) hp
    _ = _ := by rw [← Finset.mul_sum, mask_total hc, mul_one]

end Peel

end Landau
