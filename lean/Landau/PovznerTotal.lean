-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ModerateAbsorb

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma summed_drift_pairs {n : ℕ} (A B D : Idx n → ℝ)
    (Q : Idx n → Idx n → ℝ) (c C : ℝ)
    (hQ : ∀ i j, Q i j ≤ C * A i * A j - c * (B i * D j + B j * D i)) :
    (∑ i, ∑ j, Q i j) ≤
      C * (∑ i, A i) ^ 2 - 2 * c * (∑ i, B i) * (∑ j, D j) := by
  calc
    _ ≤ ∑ i, ∑ j, (C * A i * A j - c * (B i * D j + B j * D i)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hQ i j
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      ring

theorem summed_drift {s c C : ℝ} (hs : 0 < s) (hc : 0 < c) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n → ∀ (Y : Idx n → ℝ) (Q : Idx n → Idx n → ℝ),
      (∀ i, 0 ≤ Y i) → (∑ i, Y i) = 3 * Count n →
      (∀ i j, Q i j ≤ C*(1+Y i)^(s/2)*(1+Y j)^(s/2) -
        c*((1+Y i)^s*(1-Y j/12)+(1+Y j)^s*(1-Y i/12))) →
      (∑ i, ∑ j, Q i j) / (2 * Count n * (Count n-1)) ≤ K := by
  obtain ⟨K, hK, hAbs⟩ := absorb_moment_sum hs hc hC
  refine ⟨K, hK, ?_⟩
  intro n _hn Y Q hY hsum hQ
  have hones : (∑ _i : Idx n, (1 : ℝ)) = Count n := by
    simp [Idx, Count]
  have hX : (∑ i, (1 + Y i)) ≤ 4 * Count n := by
    rw [Finset.sum_add_distrib, hones, hsum]
    linarith
  have hD : (∑ i, (1 - Y i / 12)) = 3 * Count n / 4 := by
    rw [Finset.sum_sub_distrib, hones, ← Finset.sum_div, hsum]
    ring
  have hA := hAbs n (fun i => 1 + Y i)
    (fun i => le_add_of_nonneg_right (hY i)) hX
  have hpair := summed_drift_pairs (n := n)
    (fun i => (1 + Y i) ^ (s / 2))
    (fun i => (1 + Y i) ^ s)
    (fun i => 1 - Y i / 12) Q c C hQ
  rw [hD] at hpair
  have hN2 : 2 ≤ Count n := by
    unfold Count
    exact_mod_cast (show 2 ≤ n + 2 by omega)
  have hN : 0 < Count n := by linarith
  have hden : 0 < 2 * Count n * (Count n - 1) := by
    exact mul_pos (mul_pos (by norm_num) hN) (by linarith)
  have hscale : Count n ^ 2 ≤ 2 * Count n * (Count n - 1) := by
    nlinarith [mul_nonneg hN.le (sub_nonneg.mpr hN2)]
  have hp : 0 ≤ ∑ i, (1 + Y i) ^ s := by
    exact Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (by linarith [hY i]) _
  apply (div_le_iff₀ hden).2
  refine le_trans hpair (le_trans ?_ (mul_le_mul_of_nonneg_left hscale hK.le))
  linarith only [hA, mul_nonneg (mul_pos hc hN).le hp]

end Landau
