-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut
public import Landau.PowerDom

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

private lemma gradient_norm_sq (x : V) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]

private lemma gradient_cross_sq (v w : V) :
    ‖cross v w‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖v-w‖ ^ 2 := by
  let d : ℝ := v 0 * (v 0 - w 0) + v 1 * (v 1 - w 1) +
    v 2 * (v 2 - w 2)
  have heq : ‖cross v w‖ ^ 2 + d ^ 2 = ‖v‖ ^ 2 * ‖v-w‖ ^ 2 := by
    rw [gradient_norm_sq (cross v w), gradient_norm_sq v,
      gradient_norm_sq (v-w)]
    change (v 1 * w 2 - v 2 * w 1) ^ 2 +
      (v 2 * w 0 - v 0 * w 2) ^ 2 +
      (v 0 * w 1 - v 1 * w 0) ^ 2 + d ^ 2 =
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) *
      ((v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 + (v 2 - w 2) ^ 2)
    dsimp only [d]
    ring
  exact (le_add_of_nonneg_right (sq_nonneg d)).trans_eq heq

private lemma gradient_norm_diff_sq (v w : V) :
    (‖v‖ ^ 2 - ‖w‖ ^ 2) ^ 2 ≤ 2 * size v w * ‖v-w‖ ^ 2 := by
  have hsub : (‖v‖ - ‖w‖) ^ 2 ≤ ‖v-w‖ ^ 2 := by
    simpa only [sq_abs] using
      (pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le v w) 2)
  have hadd : (‖v‖ + ‖w‖) ^ 2 ≤ 2 * size v w := by
    unfold size weight
    nlinarith [sq_nonneg (‖v‖ - ‖w‖)]
  calc
    (‖v‖ ^ 2 - ‖w‖ ^ 2) ^ 2 =
        (‖v‖ + ‖w‖) ^ 2 * (‖v‖ - ‖w‖) ^ 2 := by ring
    _ ≤ 2 * size v w * ‖v-w‖ ^ 2 :=
      mul_le_mul hadd hsub (sq_nonneg _) (by unfold size weight; positivity)

private lemma gradient_deriv_sq (hk : 2 ≤ k) (hφ : testPower k φ)
    (v w : V) :
    (deriv φ (‖v‖ ^ 2) - deriv φ (‖w‖ ^ 2)) ^ 2 ≤
      (k * (k-1) * size v w ^ (k-2)) ^ 2 *
        (‖v‖ ^ 2 - ‖w‖ ^ 2) ^ 2 := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have hk2 : 0 ≤ k - 2 := by linarith
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < deriv (deriv φ) t := by
    rw [(hφ.2.1 t ht).2]
    positivity
  have hv : ‖v‖ ^ 2 ∈ Icc (0 : ℝ) (size v w - 1) := by
    refine ⟨sq_nonneg _, ?_⟩
    unfold size weight
    linarith [sq_nonneg ‖w‖]
  have hw : ‖w‖ ^ 2 ∈ Icc (0 : ℝ) (size v w - 1) := by
    refine ⟨sq_nonneg _, ?_⟩
    unfold size weight
    linarith [sq_nonneg ‖v‖]
  have hd : ∀ t ∈ Icc (0 : ℝ) (size v w - 1),
      DifferentiableAt ℝ (deriv φ) t := by
    intro t ht
    by_contra h
    exact (hpos t ht.1).ne' (deriv_zero_of_not_differentiableAt h)
  have hb : ∀ t ∈ Icc (0 : ℝ) (size v w - 1),
      ‖deriv (deriv φ) t‖ ≤ k * (k-1) * size v w ^ (k-2) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 1 + t ≤ size v w := by linarith [ht.2]
    rw [Real.norm_eq_abs, abs_of_pos (hpos t ht0), (hφ.2.1 t ht0).2]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) ht1 hk2) (by positivity)
  have hm := (convex_Icc (0 : ℝ) (size v w - 1)).norm_image_sub_le_of_norm_deriv_le
    hd hb hw hv
  simp only [Real.norm_eq_abs] at hm
  have hs := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rwa [sq_abs, mul_pow, sq_abs] at hs

private lemma gradient_power (hk : 2 ≤ k) (v w : V) :
    size v w ^ (2*k-2) =
      (size v w ^ (k-2)) ^ 2 * size v w ^ 2 := by
  have hs : 0 < size v w := by
    unfold size weight
    positivity
  rw [show 2*k-2 = ((k-2)+(k-2)) + (1+1) by ring,
    Real.rpow_add hs, Real.rpow_add hs, Real.rpow_add hs, Real.rpow_one]
  ring

theorem pair_gradient_size (hk : 2 ≤ k) (hφ : testPower k φ) (v w : V) :
    ‖pairTest φ v w‖^2 ≤
      8*k^2*(k-1)^2 * size v w ^ (2*k-2) * (‖v-w‖^2)^2 := by
  have hs : 0 < size v w := by
    unfold size weight
    positivity
  have hv : ‖v‖ ^ 2 ≤ size v w := by
    unfold size weight
    linarith [sq_nonneg ‖w‖]
  have hc : ‖cross v w‖ ^ 2 ≤ size v w * ‖v-w‖ ^ 2 :=
    (gradient_cross_sq v w).trans
      (mul_le_mul_of_nonneg_right hv (sq_nonneg _))
  have hd : (deriv φ (‖v‖ ^ 2) - deriv φ (‖w‖ ^ 2)) ^ 2 ≤
      (k * (k-1) * size v w ^ (k-2)) ^ 2 *
        (2 * size v w * ‖v-w‖ ^ 2) :=
    (gradient_deriv_sq hk hφ v w).trans
      (mul_le_mul_of_nonneg_left (gradient_norm_diff_sq v w) (sq_nonneg _))
  unfold pairTest
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]
  calc
    _ ≤ (2 : ℝ) ^ 2 *
        ((k * (k-1) * size v w ^ (k-2)) ^ 2 *
          (2 * size v w * ‖v-w‖ ^ 2)) *
        (size v w * ‖v-w‖ ^ 2) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
        hc (sq_nonneg _) (by positivity)
    _ = 8*k^2*(k-1)^2 * size v w ^ (2*k-2) * (‖v-w‖^2)^2 := by
      rw [gradient_power hk v w]
      ring

end Soft

end Landau
