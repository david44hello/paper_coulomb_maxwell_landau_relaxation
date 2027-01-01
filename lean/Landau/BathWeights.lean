-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

theorem score_variance {a b c d q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hq : q ∈ Icc (0:ℝ) 2) :
    (((-2*a - q*b)/(a+b) - (-2*c - q*d)/(c+d))^2 * ((a+b)*(c+d))) ≤
      4 * (b*c + a*d) := by
  have hab : 0 < a + b := add_pos ha hb
  have hcd : 0 < c + d := add_pos hc hd
  have hprod : 0 < (a+b)*(c+d) := mul_pos hab hcd
  have hid :
      ((-2*a - q*b)/(a+b) - (-2*c - q*d)/(c+d)) * ((a+b)*(c+d)) =
        (2-q) * (b*c-a*d) := by
    field_simp [hab.ne', hcd.ne'] <;> ring
  have hq2 : (2-q)^2 ≤ (2:ℝ)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hq.2) (sub_le_self _ hq.1) 2
  have hdiff : (b*c-a*d)^2 ≤ (b*c+a*d)^2 := by
    nlinarith only [mul_nonneg (mul_nonneg hb.le hc.le) (mul_nonneg ha.le hd.le)]
  have hsum : b*c+a*d ≤ (a+b)*(c+d) := by
    nlinarith only [mul_nonneg ha.le hc.le, mul_nonneg hb.le hd.le]
  apply le_of_mul_le_mul_right _ hprod
  rw [mul_assoc, ← pow_two, ← mul_pow, hid, mul_pow]
  calc
    _ ≤ (2:ℝ)^2 * (b*c+a*d)^2 :=
      mul_le_mul hq2 hdiff (sq_nonneg _) (sq_nonneg _)
    _ = 4 * (b*c+a*d) * (b*c+a*d) := by ring
    _ ≤ 4 * (b*c+a*d) * ((a+b)*(c+d)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)

end Bath

end Landau
