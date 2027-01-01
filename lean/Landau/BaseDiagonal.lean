-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma root_sum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (B C : ℝ) :
    (√x * B + √y * C)^2 ≤ (x+y) * (B^2+C^2) := by
  have h : (√x*B+√y*C)^2 + (√x*C-√y*B)^2 = ((√x)^2+(√y)^2)*(B^2+C^2) := by ring
  rw [sq_sqrt hx,sq_sqrt hy] at h
  linarith only [h,sq_nonneg (√x*C-√y*B)]

theorem major_projection {l m r A B C : ℝ} (hl : 0 < l) (hm : 0 ≤ m)
    (hr : 0 ≤ r) (hh : m + r ≤ l)
    (ht : √l * A + √m * B + √r * C = 0) :
    A^2 ≤ B^2 + C^2 := by
  have he : √m * B + √r * C = -(√l * A) := by linarith
  have h := (root_sum hm hr B C).trans
    (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [he,neg_sq,mul_pow,sq_sqrt hl.le] at h
  exact le_of_mul_le_mul_left h hl

theorem major_perpendicular {l m r D U V B C : ℝ} (hl : 0 < l) (hm : 0 ≤ m)
    (hr : 0 ≤ r) (hh : m+r ≤ l) (hd : 0 ≤ D) (hUV : U^2 + V^2 ≤ D)
    (ht : √l * D = √m * U * B + √r * V * C) :
    D ≤ B^2 + C^2 := by
  rcases hd.eq_or_lt with h | hd
  · exact h.ge.trans (by positivity)
  have he : l*D^2 = (√m*(U*B)+√r*(V*C))^2 := by
    rw [← mul_assoc,← mul_assoc (√r),← ht,mul_pow,sq_sqrt hl.le]
  have hu : (U*B)^2 + (V*C)^2 ≤ D * (B^2 + C^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hUV (by positivity))
    nlinarith only [sq_nonneg (U*C),sq_nonneg (V*B)]
  have h := (root_sum hm hr (U*B) (V*C)).trans (mul_le_mul hh hu (by positivity) hl.le)
  apply le_of_mul_le_mul_left _ (mul_pos hl hd)
  linarith only [he,h]

end Landau
