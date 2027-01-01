-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

theorem weighted_total {C s : ℝ} (hc : 0 ≤ C) (x : Gas n) (hx : x ∈ shell n)
    (Q : V → V → ℝ)
    (hQ : ∀ v w, Q v w ≤ C * weight v ^ s * weight w) :
    totalQ Q x ≤ 4*C * levelMoment s x := by
  have hN : (2 : ℝ) ≤ Count n := by
    unfold Count
    exact_mod_cast (show 2 ≤ n + 2 by omega)
  have hpos : 0 < Count n := by linarith
  have hminus : 0 < Count n - 1 := by linarith
  have hw : (∑ i, weight (x i)) = 4 * Count n := by
    have he : (∑ i, ‖x i‖ ^ 2) = 3 * Count n := hx.1
    have hones : (∑ _i : Idx n, (1 : ℝ)) = Count n := by
      simp [Idx, Count]
    simp only [weight, Finset.sum_add_distrib, hones, he]
    ring
  have hs : 0 ≤ ∑ i, weight (x i) ^ s := by
    apply Finset.sum_nonneg
    intro i _
    unfold weight
    positivity
  have hsum : (∑ i, ∑ j, Q (x i) (x j)) ≤
      C * (∑ i, weight (x i) ^ s) * (4 * Count n) := by
    calc
      _ ≤ ∑ i, ∑ j, C * weight (x i) ^ s * weight (x j) := by
        exact Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => hQ (x i) (x j)
      _ = _ := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, hw]
  unfold totalQ levelMoment
  apply (div_le_iff₀ (show 0 < 2 * Count n * (Count n - 1) by positivity)).2
  refine hsum.trans ?_
  calc
    _ ≤ C * (∑ i, weight (x i) ^ s) * (8 * (Count n - 1)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc hs)
      linarith
    _ = 4 * C * (((∑ i, weight (x i) ^ s) / Count n) * Count n) *
        (2 * (Count n - 1)) := by
      rw [div_mul_cancel₀ _ hpos.ne']
      ring
    _ = _ := by ring

end Soft

end Landau
