-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PowerDrift
public import Landau.PowerDom

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma power_norm_sq (x : V) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  unfold dotProduct
  exact Finset.sum_congr rfl (fun i _ => pow_two (x i))

open Matrix in
private lemma power_cross_sq (v w : V) :
    ‖cross v w‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [power_norm_sq (cross v w), power_norm_sq v, power_norm_sq w]
  change ((v.ofLp ⨯₃ w.ofLp) ⬝ᵥ (v.ofLp ⨯₃ w.ofLp)) ≤ _
  rw [cross_dot_cross]
  have hcomm : w.ofLp ⬝ᵥ v.ofLp = v.ofLp ⬝ᵥ w.ofLp := by
    unfold dotProduct
    exact Finset.sum_congr rfl (fun i _ => mul_comm (w.ofLp i) (v.ofLp i))
  rw [hcomm]
  exact sub_le_self _ (mul_self_nonneg _)

theorem power_pair_upper {k γ : ℝ} (hk : 1 < k) (hg : -2 ≤ γ) (hg' : γ ≤ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℝ → ℝ) (d : ℝ), 0 ≤ d → d ≤ 1 →
      (∀ r : ℝ, 0 ≤ r → deriv φ r = k*(d+r)^(k-1) ∧
        deriv (deriv φ) r = k*(k-1)*(d+r)^(k-2)) →
      ∀ ε : ℝ, 0 < ε → ∀ v w : V, ‖w‖ ≤ ‖v‖ →
        pairQ γ ε φ v w ≤ C * (1+‖v‖^2)^((k+γ/2)/2) * (1+‖w‖^2)^((k+γ/2)/2) := by
  obtain ⟨R, hR, habs⟩ := povzner_absorb hk
  obtain ⟨C, hC, hcomp⟩ :=
    comparable_pair hk hg hg' (show 1 ≤ R by linarith)
  refine ⟨C, hC, ?_⟩
  intro φ d hd hd' hφ ε he v w hwv
  let X : ℝ := d + ‖v‖ ^ 2
  let Y : ℝ := d + ‖w‖ ^ 2
  let B : ℝ := 4 * (‖v-w‖^2 + ε)^(γ/2) * k
  have hk0 : 0 < k := by linarith
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hv : ‖v‖ ^ 2 ≤ X := le_add_of_nonneg_left hd
  have hw : ‖w‖ ^ 2 ≤ Y := le_add_of_nonneg_left hd
  have hX0 : 0 ≤ X := (sq_nonneg ‖v‖).trans hv
  have hY0 : 0 ≤ Y := (sq_nonneg ‖w‖).trans hw
  have hYX : Y ≤ X :=
    add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg w) hwv 2)
  have hA : ‖cross v w‖ ^ 2 ≤ X * Y :=
    (power_cross_sq v w).trans (mul_le_mul hv hw (sq_nonneg ‖w‖) hX0)
  have hs : 0 ≤ (k + γ/2)/2 := by linarith
  have hX1 : X ≤ 1 + ‖v‖ ^ 2 := add_le_add hd' le_rfl
  have hY1 : Y ≤ 1 + ‖w‖ ^ 2 := add_le_add hd' le_rfl
  have hmono :
      C * X^((k+γ/2)/2) * Y^((k+γ/2)/2) ≤
        C * (1+‖v‖^2)^((k+γ/2)/2) * (1+‖w‖^2)^((k+γ/2)/2) := by
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hX0 hX1 hs) hC.le)
      (Real.rpow_le_rpow hY0 hY1 hs)
      (Real.rpow_nonneg hY0 _)
      (mul_nonneg hC.le (Real.rpow_nonneg (hX0.trans hX1) _))
  have htarget : 0 ≤ C * X^((k+γ/2)/2) * Y^((k+γ/2)/2) :=
    mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg hX0 _))
      (Real.rpow_nonneg hY0 _)
  have hq : pairQ γ ε φ v w =
      B * ((k-1)*(X^(k-2)+Y^(k-2))*‖cross v w‖^2 -
        (X^(k-1)-Y^(k-1))*(X-Y)) := by
    obtain ⟨hv₁, hv₂⟩ := hφ (‖v‖^2) (sq_nonneg ‖v‖)
    obtain ⟨hw₁, hw₂⟩ := hφ (‖w‖^2) (sq_nonneg ‖w‖)
    unfold pairQ
    rw [hv₂, hw₂, hv₁, hw₁]
    dsimp [B, X, Y]
    ring
  refine le_trans ?_ hmono
  rw [hq]
  by_cases hfar : 0 < Y ∧ R * Y ≤ X
  · have hX : 0 < X := lt_of_lt_of_le hfar.1 hYX
    have ha := habs X Y (‖cross v w‖^2) hX hfar.1 hfar.2 hA
    have hneg : -(1/4 : ℝ) * X^k ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.rpow_nonneg hX0 _)
    exact (mul_nonpos_of_nonneg_of_nonpos hB (ha.trans hneg)).trans htarget
  have hdiss : 0 ≤ (X^(k-1)-Y^(k-1))*(X-Y) :=
    mul_nonneg
      (sub_nonneg.mpr (Real.rpow_le_rpow hY0 hYX (sub_nonneg.mpr hk.le)))
      (sub_nonneg.mpr hYX)
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ hdiss) hB).trans ?_
  rcases hY0.eq_or_lt with hY | hY
  · have hz : ‖cross v w‖^2 = 0 := by
      apply le_antisymm _ (sq_nonneg _)
      simpa only [← hY, mul_zero] using hA
    rw [hz, mul_zero, mul_zero]
    exact htarget
  · have hX : 0 < X := lt_of_lt_of_le hY hYX
    have hXY : X ≤ R * Y := by
      by_contra! hlt
      exact hfar ⟨hY, hlt.le⟩
    rw [← mul_assoc, ← mul_assoc]
    exact hcomp v w ε X Y he hX hY hv hw hYX hXY

end Landau
