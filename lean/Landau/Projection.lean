-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference
public import Landau.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private theorem sum_center_zero {n : ℕ} (w : Gas n) :
    (∑ i, center w i) = 0 := by
  have hn : 0 < Count n := by
    unfold Count
    positivity
  unfold center
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  change (∑ i, w i) - (Count n * (Count n)⁻¹) • (∑ i, w i) = 0
  rw [mul_inv_cancel₀ hn.ne', one_smul, sub_self]

theorem project_tangent {n : ℕ} {x : Gas n} (hx : x ∈ shell n) (w : Gas n) :
    Tangent x (tangentPart x w) := by
  change energy x = 3 * Count n ∧ (∑ i, x i) = 0 at hx
  have hn : 0 < Count n := by
    unfold Count
    positivity
  let c := (∑ r, inner ℝ (x r) (w r)) / (3 * Count n)
  have hc : c * (3 * Count n) = ∑ r, inner ℝ (x r) (w r) := by
    exact div_mul_cancel₀ _ (by positivity)
  constructor
  · change (∑ i, (center w i - c • x i)) = 0
    rw [Finset.sum_sub_distrib, sum_center_zero, ← Finset.smul_sum,
      hx.2, smul_zero, sub_zero]
  · have hm :
        (∑ i, inner ℝ (x i) ((Count n)⁻¹ • ∑ j, w j)) = 0 := by
      rw [← sum_inner, hx.2, inner_zero_left]
    have hr :
        (∑ i, inner ℝ (x i) (c • x i)) =
          ∑ i, inner ℝ (x i) (w i) := by
      simp only [inner_smul_right, real_inner_self_eq_norm_sq,
        ← Finset.mul_sum]
      change c * energy x = _
      rw [hx.1, hc]
    change (∑ i, inner ℝ (x i) (center w i - c • x i)) = 0
    simp only [center, inner_sub_right, Finset.sum_sub_distrib]
    rw [hm, hr, sub_zero, sub_self]

private theorem cross_sub_parallel (z v : V) (a : ℝ) :
    cross z (v - a • z) = cross z v := by
  unfold cross
  refine congrArg (WithLp.toLp 2) ?_
  funext k
  fin_cases k
  · change z 1 * (v 2 - a * z 2) - z 2 * (v 1 - a * z 1) =
      z 1 * v 2 - z 2 * v 1
    ring
  · change z 2 * (v 0 - a * z 0) - z 0 * (v 2 - a * z 2) =
      z 2 * v 0 - z 0 * v 2
    ring
  · change z 0 * (v 1 - a * z 1) - z 1 * (v 0 - a * z 0) =
      z 0 * v 1 - z 1 * v 0
    ring

theorem project_rotation {n : ℕ} (x w : Gas n) :
    pairSq x (tangentPart x w) = pairSq x w := by
  let c := (∑ r, inner ℝ (x r) (w r)) / (3 * Count n)
  have hd (i j : Idx n) :
      tangentPart x w i - tangentPart x w j =
        (w i - w j) - c • (x i - x j) := by
    change (w i - (Count n)⁻¹ • (∑ r, w r) - c • x i) -
        (w j - (Count n)⁻¹ • (∑ r, w r) - c • x j) =
      (w i - w j) - c • (x i - x j)
    rw [smul_sub]
    abel
  unfold pairSq
  simp only [hd, cross_sub_parallel]

theorem reduced_nonneg {n : ℕ} {x : Gas n} (hx : x ∈ shell n) (w : Gas n) :
    0 ≤ reducedAt x w := by
  change energy x = 3 * Count n ∧ (∑ i, x i) = 0 at hx
  have hn : 0 < Count n := by
    unfold Count
    positivity
  unfold reducedAt
  apply Finset.sum_nonneg
  intro j _
  apply sub_nonneg.mpr
  apply (div_le_iff₀ hn).2
  calc
    (∑ i, inner ℝ (x i) (w j) ^ 2) ≤
        ∑ i, ‖x i‖ ^ 2 * ‖w j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_pow]
      exact sq_le_sq.mpr
        ((abs_real_inner_le_norm (x i) (w j)).trans (le_abs_self _))
    _ = energy x * ‖w j‖ ^ 2 := by
      rw [← Finset.sum_mul]
      rfl
    _ = 3 * ‖w j‖ ^ 2 * Count n := by
      rw [hx.1]
      ring

end Landau
