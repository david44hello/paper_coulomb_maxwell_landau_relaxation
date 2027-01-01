-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Extract the exact linear-growth constant from the polynomial comparison. -/
theorem linear_growth_bound {c δ B t h₀ H : ℝ}
    (hc : 0 < c) (hd : 0 < δ) (hd1 : δ < 1) (hb : 0 < B) (ht : 0 ≤ t)
    (hh : 0 ≤ H) (hm : H ≤ h₀)
    (hpower : 0 < t → H ≤ ((2 : ℝ) ^ (1 + 2 * δ) /
      ((c * B ^ (-δ)) * (2 ^ δ - 1) * (((1+t)^(1-δ) - 1)/(1-δ)))) ^ (1/δ)) :
    H ≤ max ((2 : ℝ)^((1-δ)/δ)) (((2 : ℝ)^(1+2*δ) * (1-δ) /
      (c * (2^δ - 1) * (1 - 2^(-(1-δ))))) ^ (1/δ)) *
      (B + h₀) * (1+t)^(-((1-δ)/δ)) := by
  have ht' : 0 < 1 + t := by linarith
  have ha : 0 < 1 - δ := sub_pos.mpr hd1
  have hq : 0 < (1 - δ) / δ := div_pos ha hd
  have hh₀ : 0 ≤ h₀ := hh.trans hm
  have htwo : (0 : ℝ) < 2 := by norm_num
  have htime : 0 < (1 + t) ^ ((1 - δ) / δ) :=
    Real.rpow_pos_of_pos ht' _
  rw [Real.rpow_neg ht'.le, ← div_eq_mul_inv, le_div_iff₀ htime]
  rcases lt_or_ge t 1 with h | h
  · have hsmall : (1 + t) ^ ((1 - δ) / δ) ≤ (2 : ℝ) ^ ((1 - δ) / δ) :=
      Real.rpow_le_rpow ht'.le (by linarith) hq.le
    rw [mul_comm H]
    refine mul_le_mul (hsmall.trans (le_max_left _ _)) ?_ hh ?_
    · linarith
    · exact (Real.rpow_pos_of_pos htwo _).le.trans (le_max_left _ _)
  · have ht1 : (2 : ℝ) ≤ 1 + t := by linarith
    have hd2 : 0 < (2 : ℝ) ^ δ - 1 :=
      sub_pos.mpr (Real.one_lt_rpow (by norm_num) hd)
    have ha2 : 1 < (2 : ℝ) ^ (1 - δ) :=
      Real.one_lt_rpow (by norm_num) ha
    have ha2pos : 0 < (2 : ℝ) ^ (1 - δ) :=
      Real.rpow_pos_of_pos htwo _
    let D : ℝ := 1 - (2 : ℝ) ^ (-(1 - δ))
    have hD : 0 < D := by
      dsimp only [D]
      rw [Real.rpow_neg htwo.le]
      apply sub_pos.mpr
      rw [← one_div, div_lt_iff₀ ha2pos, one_mul]
      exact ha2
    let X : ℝ := (1 + t) ^ (1 - δ)
    have hX : 0 < X := Real.rpow_pos_of_pos ht' _
    have hlow : D * X ≤ X - 1 := by
      have hx : (2 : ℝ) ^ (1 - δ) ≤ X :=
        Real.rpow_le_rpow htwo.le ht1 ha.le
      have hratio : 1 ≤ X / (2 : ℝ) ^ (1 - δ) := by
        rw [le_div_iff₀ ha2pos, one_mul]
        exact hx
      dsimp only [D]
      rw [Real.rpow_neg htwo.le, sub_mul, one_mul,
        mul_comm ((2 : ℝ) ^ (1 - δ))⁻¹ X, ← div_eq_mul_inv]
      exact sub_le_sub_left hratio X
    have hXm : 0 < X - 1 := (mul_pos hD hX).trans_le hlow
    let K : ℝ := (2 : ℝ) ^ (1 + 2 * δ) * (1 - δ) /
      (c * (2 ^ δ - 1) * D)
    have hK : 0 < K :=
      div_pos (mul_pos (Real.rpow_pos_of_pos htwo _) ha)
        (mul_pos (mul_pos hc hd2) hD)
    have hBδ : 0 < B ^ δ := Real.rpow_pos_of_pos hb _
    have hbase : (2 : ℝ) ^ (1 + 2 * δ) /
        ((c * B ^ (-δ)) * (2 ^ δ - 1) * ((X - 1) / (1 - δ))) ≤
        K * B ^ δ / X := by
      calc
        _ ≤ (2 : ℝ) ^ (1 + 2 * δ) /
            ((c * B ^ (-δ)) * (2 ^ δ - 1) * ((D * X) / (1 - δ))) := by
          refine div_le_div_of_nonneg_left ?_ ?_ ?_
          · positivity
          · positivity
          · exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hlow ha.le) (by positivity)
        _ = K * B ^ δ / X := by
          dsimp only [K]
          rw [Real.rpow_neg hb.le]
          simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
          <;> ring
    have hbase0 : 0 ≤ (2 : ℝ) ^ (1 + 2 * δ) /
        ((c * B ^ (-δ)) * (2 ^ δ - 1) * ((X - 1) / (1 - δ))) := by
      positivity
    have hbound := (hpower (lt_of_lt_of_le zero_lt_one h)).trans
      (Real.rpow_le_rpow hbase0 hbase (show (0 : ℝ) ≤ 1 / δ by positivity))
    have hBpow : (B ^ δ) ^ (1 / δ) = B := by
      rw [← Real.rpow_mul hb.le, mul_one_div, div_self hd.ne', Real.rpow_one]
    have hXpow : X ^ (1 / δ) = (1 + t) ^ ((1 - δ) / δ) := by
      dsimp only [X]
      rw [← Real.rpow_mul ht'.le, mul_one_div]
    rw [Real.div_rpow (mul_pos hK hBδ).le hX.le,
      Real.mul_rpow hK.le hBδ.le, hBpow, hXpow] at hbound
    refine ((le_div_iff₀ htime).mp hbound).trans ?_
    refine mul_le_mul (le_max_right _ _) ?_ hb.le ?_
    · linarith
    · exact (Real.rpow_pos_of_pos hK _).le.trans (le_max_right _ _)

end Landau
