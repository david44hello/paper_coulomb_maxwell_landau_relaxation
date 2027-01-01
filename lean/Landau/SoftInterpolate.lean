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

private lemma power_split {s R t : ℝ} (hs : 1 ≤ s) (hs' : s ≤ k)
    (hR : 0 < R) (ht : 0 < t) :
    t ^ s ≤ R ^ (s - 1) * t + R ^ (s - k) * t ^ k := by
  rcases le_total t R with h | h
  · calc
      t ^ s = t ^ (s - 1) * t ^ (1 : ℝ) := by
        rw [← Real.rpow_add ht, sub_add_cancel]
      _ = t ^ (s - 1) * t := by rw [Real.rpow_one]
      _ ≤ R ^ (s - 1) * t :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow ht.le h (sub_nonneg.mpr hs)) ht.le
      _ ≤ R ^ (s - 1) * t + R ^ (s - k) * t ^ k :=
        le_add_of_nonneg_right (mul_nonneg
          (Real.rpow_pos_of_pos hR _).le (Real.rpow_pos_of_pos ht _).le)
  · calc
      t ^ s = R ^ (s - k) * (R ^ (k - s) * t ^ s) := by
        rw [← mul_assoc, ← Real.rpow_add hR,
          show s - k + (k - s) = 0 by ring, Real.rpow_zero, one_mul]
      _ ≤ R ^ (s - k) * (t ^ (k - s) * t ^ s) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hR.le h (sub_nonneg.mpr hs'))
            (Real.rpow_pos_of_pos ht _).le)
          (Real.rpow_pos_of_pos hR _).le
      _ = R ^ (s - k) * t ^ k := by
        rw [← Real.rpow_add ht, sub_add_cancel]
      _ ≤ R ^ (s - 1) * t + R ^ (s - k) * t ^ k :=
        le_add_of_nonneg_left (mul_nonneg
          (Real.rpow_pos_of_pos hR _).le ht.le)

private lemma sum_weight_shell (x : Gas n) (hx : x ∈ shell n) :
    (∑ i, weight (x i)) = 4 * Count n := by
  have h1 : (∑ _i : Idx n, (1 : ℝ)) = Count n := by
    simp [Idx, Count]
  unfold weight
  rw [Finset.sum_add_distrib, h1]
  change Count n + energy x = 4 * Count n
  rw [hx.1]
  ring

theorem moment_level_upper {s R : ℝ} (hs : 1 ≤ s) (hs' : s ≤ k) (hR : 0 < R)
    (x : Gas n) (hx : x ∈ shell n) :
    levelMoment s x ≤ 4*R^(s-1) + R^(s-k)*levelMoment k x := by
  have hN : 0 < Count n := by
    unfold Count
    positivity
  unfold levelMoment
  calc
    (∑ i, weight (x i) ^ s) / Count n ≤
        (∑ i, (R ^ (s - 1) * weight (x i) +
          R ^ (s - k) * weight (x i) ^ k)) / Count n := by
      apply div_le_div_of_nonneg_right _ hN.le
      apply Finset.sum_le_sum
      intro i _
      apply power_split hs hs' hR
      unfold weight
      positivity
    _ = 4 * R ^ (s - 1) +
        R ^ (s - k) * ((∑ i, weight (x i) ^ k) / Count n) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_weight_shell x hx]
      field_simp [hN.ne'] <;> ring

end Soft

end Landau
