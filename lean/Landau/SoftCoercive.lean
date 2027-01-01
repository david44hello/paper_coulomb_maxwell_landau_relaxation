-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut
public import Landau.PowHigh

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

private lemma soft_sq_add {a b c : ℝ} (ha : 0 ≤ a) (h : a ≤ b + c) :
    a ^ 2 ≤ 2 * b ^ 2 + 2 * c ^ 2 := by
  nlinarith only [mul_self_le_mul_self ha h, sq_nonneg (b - c)]

private lemma soft_factor (α ε : ℝ) (φ : ℝ → ℝ) (v w : V)
    (hZ : 0 < ‖v - w‖ ^ 2 + ε) :
    pairQ (-2-α) ε φ v w =
      (‖v - w‖ ^ 2 + ε) ^ (-(α / 2)) * pairQ (-2) ε φ v w := by
  unfold pairQ
  rw [show (-2 - α) / 2 = -(α / 2) + (-2 : ℝ) / 2 by ring,
    Real.rpow_add hZ]
  ring

private lemma soft_rescale {B Z c k α q : ℝ}
    (hB : 0 < B) (hZ : 0 < Z) (hZB : Z ≤ 5 * B)
    (ha : 0 < α) (hc : 0 < c)
    (hq : q ≤ -c * B ^ (k + (-2 : ℝ) / 2)) :
    Z ^ (-(α / 2)) * q ≤
      -(c * (5 : ℝ) ^ (-(α / 2))) * B ^ (ratePower k α) := by
  have hpow : (5 * B) ^ (-(α / 2)) ≤ Z ^ (-(α / 2)) :=
    Real.rpow_le_rpow_of_nonpos hZ hZB (by linarith)
  have hsign : -c * B ^ (k + (-2 : ℝ) / 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
      (Real.rpow_nonneg hB.le _)
  have hrate : B ^ (ratePower k α) =
      B ^ (-(α / 2)) * B ^ (k + (-2 : ℝ) / 2) := by
    rw [show ratePower k α = -(α / 2) + (k + (-2 : ℝ) / 2) by
      unfold ratePower
      ring, Real.rpow_add hB]
  calc
    Z ^ (-(α / 2)) * q
        ≤ Z ^ (-(α / 2)) * (-c * B ^ (k + (-2 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hZ.le _)
    _ ≤ (5 * B) ^ (-(α / 2)) * (-c * B ^ (k + (-2 : ℝ) / 2)) :=
          mul_le_mul_of_nonpos_right hpow hsign
    _ = -(c * (5 : ℝ) ^ (-(α / 2))) * B ^ (ratePower k α) := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hB.le, hrate]
          ring

theorem separated_negative (ha : 0 < α) (ha' : α ≤ 1) (hk : 2 ≤ k) :
    ∃ K c : ℝ, 100 ≤ K ∧ 0 < c ∧ ∀ φ, testPower k φ → ∀ ε ∈ Ioc (0:ℝ) 1,
    ∀ v w : V, K ≤ ‖v‖^2 → ‖w‖^2 ≤ 12 →
      separatedQ (-2-α) ε φ v w ≤ -c * weight v ^ (ratePower k α) := by
  obtain ⟨K, c, _, hc, hneg⟩ :=
    power_pair_negative (k := k) (γ := -2) (by linarith) le_rfl (by norm_num)
  refine ⟨max K 100, c * (5 : ℝ) ^ (-(α / 2)), le_max_right _ _,
    mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro φ hφ ε hε v w hv hw
  obtain ⟨hK, h100⟩ := max_le_iff.mp hv
  have htri : ‖v‖ ≤ ‖v - w‖ + ‖w‖ := by
    simpa only [sub_add_cancel] using norm_add_le (v - w) w
  have hsep : ¬ ‖v - w‖ ^ 2 < size v w / 16 := by
    apply not_lt_of_ge
    unfold size weight
    linarith only [h100, hw, soft_sq_add (norm_nonneg v) htri]
  have hZB : ‖v - w‖ ^ 2 + ε ≤ 5 * weight v := by
    unfold weight
    linarith only [h100, hw, hε.2,
      soft_sq_add (norm_nonneg (v - w)) (norm_sub_le v w)]
  have hZ : 0 < ‖v - w‖ ^ 2 + ε :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) hε.1
  have hB : 0 < weight v := by
    unfold weight
    positivity
  have hq := hneg φ 1 (by norm_num) le_rfl hφ.2.1 ε hε v w hK hw
  rw [separatedQ, if_neg hsep, soft_factor α ε φ v w hZ]
  exact soft_rescale (k := k) hB hZ hZB ha hc hq

end Soft

end Landau
