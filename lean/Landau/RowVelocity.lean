-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RowWork

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

private theorem work_minor (C : Spectrum) (z : Gas n)
    {b c : Row n} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    rowWork C.second (C.e 1) b z ^ 2 + rowWork C.third (C.e 2) c z ^ 2 ≤
    Count n * ((C.first + C.third) * component (C.e 1) z +
      (C.first + C.second) * component (C.e 2) z) := by
  have hm := count_pos n
  have h₃ := C.full
  have h₂ := h₃.trans C.ordered.1
  have h₁ := h₂.trans C.ordered.2
  rw [mul_add,← mul_assoc,← mul_assoc]
  refine add_le_add ((work_sq h₂.le hb _ _).trans ?_) ((work_sq h₃.le hc _ _).trans ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith [C.ordered.2]) hm.le) (component_nonnegative _ _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith [C.ordered.1]) hm.le) (component_nonnegative _ _)

private theorem rowWork_zero (l : ℝ) (e : V) (z : Gas n) :
    rowWork l e 0 z = 0 := by simp [rowWork]

theorem velocity_last (C : Spectrum) (z : Gas n) {c : Row n} (hc : ‖c‖ ≤ 1) :
    (∑ i, inner ℝ (z i) (assemble C 0 0 c i)) ^ 2 ≤ Count n * weightedRows C z := by
  have hm := count_pos n
  have hu := (spectrum_bounds C).2.2.1
  have h := work_minor C z (b := 0) (by simp) hc
  rw [rowWork_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at h
  rw [work_identity,rowWork_zero,rowWork_zero,zero_add,zero_add,weightedRows,add_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (by positivity) (component_nonnegative _ _))) hm.le)

theorem velocity_middle (C : Spectrum) (z : Gas n) {b c : Row n}
    (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    (∑ i, inner ℝ (z i) (assemble C 0 b c i)) ^ 2 ≤ 2 * Count n * weightedRows C z := by
  have hm := count_pos n
  have hu := (spectrum_bounds C).2.2.1
  have h := work_minor C z hb hc
  have h1 : 0 ≤ Count n * (3 * C.u * component (C.e 0) z) :=
    mul_nonneg hm.le (mul_nonneg (by positivity) (component_nonnegative _ _))
  rw [work_identity,rowWork_zero,zero_add,weightedRows]
  nlinarith only [h,h1,sq_nonneg (rowWork C.second (C.e 1) b z - rowWork C.third (C.e 2) c z)]

theorem velocity_first (C : Spectrum) (z : Gas n) {a b c : Row n}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    C.u * (∑ i, inner ℝ (z i) (assemble C a b c i)) ^ 2 ≤ 3 * Count n * weightedRows C z := by
  have hm := count_pos n
  have hu := (spectrum_bounds C).2.2.1
  have hu' : C.u ≤ 1 := by linarith [(spectrum_bounds C).2.2.2.1]
  have hl := (C.full.trans C.ordered.1).trans C.ordered.2
  have ht : C.first ≤ 3 := by linarith [C.trace,C.full,C.ordered.1]
  have h0 := work_sq hl.le ha (C.e 0) z
  have hA := mul_le_mul_of_nonneg_left
    (h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hm.le)
      (component_nonnegative _ _))) hu.le
  have hB := (mul_le_of_le_one_left
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) hu').trans (work_minor C z hb hc)
  have hsq (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
    nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  rw [work_identity,weightedRows]
  exact (mul_le_mul_of_nonneg_left (hsq _ _ _) hu.le).trans (by linarith only [hA,hB])

end Landau
