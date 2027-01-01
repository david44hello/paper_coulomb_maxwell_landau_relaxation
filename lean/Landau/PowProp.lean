-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Comparison

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem power_propagate {c δ : ℝ} (hc : 0 < c) (hd : 0 < δ) (hd1 : δ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (H M : ℝ → ℝ) (D : ℝ → ℝ≥0∞) (B : ℝ),
      Balance H D → 0 < B → H 0 ≤ B →
      (∀ t, 0 ≤ t → 0 < M t ∧ M t ≤ B * (1+t)) →
      (∀ t, 0 ≤ t → ENNReal.ofReal (c * H t ^ (1+δ) / (M t)^δ) ≤ D t) →
      ∀ t : ℝ, 0 ≤ t → H t ≤ K * B * (1+t)^(-((1-δ)/δ)) := by
  have hC : 0 < Balance.polyConstant c δ := Balance.polyConstant_pos c δ
  refine ⟨2 * Balance.polyConstant c δ, mul_pos (by norm_num) hC, ?_⟩
  intro H M D B h hb h0 hm hlow t ht
  have low : ∀ᵐ s ∂volume, 0 ≤ s →
      ENNReal.ofReal (c * B ^ (-δ) * (1+s)^(-δ) * H s ^ (1+δ)) ≤ D s := by
    filter_upwards with s
    intro hs
    obtain ⟨hms, hmb⟩ := hm s hs
    have hs1 : 0 ≤ 1 + s := by linarith
    have hH : 0 ≤ H s := h.nonneg s hs
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hlow s hs)
    calc
      c * B ^ (-δ) * (1+s)^(-δ) * H s ^ (1+δ) =
          c * H s ^ (1+δ) / (B * (1+s))^δ := by
        rw [Real.rpow_neg hb.le, Real.rpow_neg hs1,
          Real.mul_rpow hb.le hs1, div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ c * H s ^ (1+δ) / (M s)^δ := by
        exact div_le_div_of_nonneg_left
          (mul_nonneg hc.le (Real.rpow_nonneg hH _))
          (Real.rpow_pos_of_pos hms _)
          (Real.rpow_le_rpow hms.le hmb hd.le)
  calc
    H t ≤ Balance.polyConstant c δ * (B + H 0) * (1+t)^(-((1-δ)/δ)) :=
      h.poly_linear hc hd hd1 hb low ht
    _ ≤ Balance.polyConstant c δ * (2 * B) * (1+t)^(-((1-δ)/δ)) := by
      apply mul_le_mul_of_nonneg_right
      · exact mul_le_mul_of_nonneg_left (by linarith) hC.le
      · exact Real.rpow_nonneg (by linarith) _
    _ = 2 * Balance.polyConstant c δ * B * (1+t)^(-((1-δ)/δ)) := by
      ring

end Landau
