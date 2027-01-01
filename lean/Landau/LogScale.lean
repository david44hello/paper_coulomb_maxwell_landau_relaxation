-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Choice of a positive logarithm scale. No division by the mass of a tail set. -/
theorem sobolev_log_scale {d a J : ℝ} (hd : 4 ≤ d) (ha : 0 < a) (ha2 : a ≤ 2)
    (hj : 0 ≤ J) :
    let p := d/(d-2)
    ∃ B : ℝ, 1 ≤ B ∧ (a+J)^p ≤ a*B ∧
      (11 + 4/(p-1)*log B)*a + 4/(p-1)/B*(a*B) ≤
        d * (2*a*log (1+J/a) + 5*a) := by
  intro p
  let y := 1+J/a
  have hy1 : 1 ≤ y := le_add_of_nonneg_right (div_nonneg hj ha.le)
  have hy : 0 < y := zero_lt_one.trans_le hy1
  have hd2 : 0 < d-2 := by linarith
  have hp : 1 < p := by
    unfold p
    rw [lt_div_iff₀ hd2]
    linarith
  have hp' : 0 < p-1 := by linarith
  have hp0 : 0 < p := by linarith
  let B := (2:ℝ)^(p-1)*y^p
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le
    (one_le_rpow (by norm_num) hp'.le) (one_le_rpow hy1 hp0.le)
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  refine ⟨B,hB,?_,?_⟩
  · have heq : a+J = a*y := by unfold y; field_simp
    have hpa : a^p = a * a^(p-1) := by
      conv_lhs => rw [← sub_add_cancel p 1, Real.rpow_add ha, Real.rpow_one, mul_comm]
    rw [heq,Real.mul_rpow ha.le hy.le,hpa]
    unfold B
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ha.le ha2 hp'.le) ha.le) (by positivity)
  · have he : (4:ℝ)/(p-1) = 2*(d-2) := by
      rw [div_eq_iff hp'.ne']
      unfold p
      field_simp
      ring
    have hlog : 4/(p-1)*log B = 4*log 2 + 2*d*log y := by
      unfold B
      rw [log_mul (by positivity) (by positivity), log_rpow (by norm_num : (0:ℝ) < 2),
        log_rpow hy, mul_add, ← mul_assoc, div_mul_cancel₀ _ hp'.ne', he,
        ← mul_assoc, show 2*(d-2)*p = 2*d by unfold p; field_simp]
    rw [hlog,show 4/(p-1)/B * (a*B) = 2*(d-2)*a by rw [he]; field_simp]
    have hlog2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    change (11 + (4*log 2 + 2*d*log y))*a + 2*(d-2)*a ≤ d*(2*a*log y + 5*a)
    nlinarith [mul_le_mul_of_nonneg_right hlog2 ha.le,
      mul_le_mul_of_nonneg_right hd ha.le]

end Landau
