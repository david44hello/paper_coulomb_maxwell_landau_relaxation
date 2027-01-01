-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Regularization
public import Landau.PowerDrift

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma powHigh_norm_dot (v : V) :
    ‖v‖ ^ 2 = dotProduct v.ofLp v.ofLp := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, pow_two]

private lemma powHigh_cross (v w : V) :
    ‖cross v w‖ ^ 2 ≤ ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [powHigh_norm_dot (cross v w), powHigh_norm_dot v, powHigh_norm_dot w]
  change dotProduct (v.ofLp ⨯₃ w.ofLp) (v.ofLp ⨯₃ w.ofLp) ≤ _
  rw [cross_dot_cross]
  have hc : dotProduct w.ofLp v.ofLp = dotProduct v.ofLp w.ofLp := by
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [hc]
  exact sub_le_self _ (mul_self_nonneg _)

private lemma powHigh_weight {γ Z B : ℝ} (hg : -2 ≤ γ) (hg' : γ ≤ 0)
    (hZ : 0 < Z) (hB : 0 < B) (hZB : Z ≤ 5 * B) :
    (1 / 5 : ℝ) * B ^ (γ / 2) ≤ Z ^ (γ / 2) := by
  have h5 : (1 / 5 : ℝ) ≤ (5 : ℝ) ^ (γ / 2) := by
    calc
      (1 / 5 : ℝ) = (5 : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5), Real.rpow_one, one_div]
      _ ≤ (5 : ℝ) ^ (γ / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc
    _ ≤ (5 : ℝ) ^ (γ / 2) * B ^ (γ / 2) :=
      mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hB.le _)
    _ = (5 * B) ^ (γ / 2) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hB.le]
    _ ≤ Z ^ (γ / 2) :=
      Real.rpow_le_rpow_of_nonpos hZ hZB (by linarith)

private lemma powHigh_zero {k X Y A : ℝ} (hk : 1 < k) (hX : 0 < X)
    (hY : Y = 0) (hA : A ≤ X * Y) (hA0 : 0 ≤ A) :
    (k-1)*(X^(k-2)+Y^(k-2))*A - (X^(k-1)-Y^(k-1))*(X-Y) ≤
      -(1/4) * X^k := by
  have ha : A = 0 := le_antisymm (by simpa [hY] using hA) hA0
  have he : X ^ (k - 1) * X = X ^ k := by
    calc
      _ = X ^ (k - 1) * X ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = X ^ k := by rw [← Real.rpow_add hX, sub_add_cancel]
  rw [ha, mul_zero, hY, Real.zero_rpow (sub_pos.mpr hk).ne',
    sub_zero, sub_zero, he]
  linarith only [Real.rpow_pos_of_pos hX k]

theorem power_pair_negative {k γ : ℝ} (hk : 1 < k) (hg : -2 ≤ γ) (hg' : γ ≤ 0) :
    ∃ K c : ℝ, 13 ≤ K ∧ 0 < c ∧ ∀ (φ : ℝ → ℝ) (d : ℝ), 0 ≤ d → d ≤ 1 →
      (∀ r : ℝ, 0 ≤ r → deriv φ r = k*(d+r)^(k-1) ∧
        deriv (deriv φ) r = k*(k-1)*(d+r)^(k-2)) →
      ∀ ε ∈ Ioc (0:ℝ) 1, ∀ v w : V, K ≤ ‖v‖^2 → ‖w‖^2 ≤ 12 →
        pairQ γ ε φ v w ≤ -c * (1+‖v‖^2)^(k+γ/2) := by
  obtain ⟨R, hR, hAbs⟩ := povzner_absorb hk
  have hk0 : 0 < k := by linarith
  have hR0 : 0 ≤ R := by linarith
  refine ⟨13 * R, k / (5 * (2 : ℝ)^k), by linarith, by positivity, ?_⟩
  intro φ d hd hd' hφ ε hε v w hv hw
  obtain ⟨hε0, hε1⟩ := hε
  let X : ℝ := d + ‖v‖^2
  let Y : ℝ := d + ‖w‖^2
  let B : ℝ := 1 + ‖v‖^2
  let Z : ℝ := ‖v-w‖^2 + ε
  have hv13 : 13 ≤ ‖v‖^2 := by linarith only [hv, hR]
  have hX : 0 < X := by
    dsimp only [X]
    linarith only [hd, hv13]
  have hY : 0 ≤ Y := by
    dsimp only [Y]
    positivity
  have hB : 0 < B := by
    dsimp only [B]
    positivity
  have hZ : 0 < Z := by
    dsimp only [Z]
    positivity
  have hY13 : Y ≤ 13 := by
    dsimp only [Y]
    linarith only [hd', hw]
  have hXY : R * Y ≤ X := by
    have hm := mul_le_mul_of_nonneg_left hY13 hR0
    dsimp only [X]
    linarith only [hm, hv, hd]
  have hA : ‖cross v w‖^2 ≤ X * Y := by
    apply (powHigh_cross v w).trans
    have hvX : ‖v‖^2 ≤ X := by
      dsimp only [X]
      linarith only [hd]
    have hwY : ‖w‖^2 ≤ Y := by
      dsimp only [Y]
      linarith only [hd]
    exact mul_le_mul hvX hwY (sq_nonneg _) hX.le
  have hbr :
      (k-1)*(X^(k-2)+Y^(k-2))*‖cross v w‖^2 -
        (X^(k-1)-Y^(k-1))*(X-Y) ≤ -(1/4) * X^k := by
    rcases hY.eq_or_lt with hy | hy
    · exact powHigh_zero hk hX hy.symm hA (sq_nonneg _)
    · exact hAbs X Y (‖cross v w‖^2) hX hy hXY hA
  have hZB : Z ≤ 5 * B := by
    have hsq : ‖v-w‖^2 ≤ (‖v‖ + ‖w‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le v w) 2
    dsimp only [Z, B]
    nlinarith only [hsq, sq_nonneg (‖v‖ - ‖w‖), hw, hv13, hε1]
  have hweight := powHigh_weight hg hg' hZ hB hZB
  have hBX : B ≤ 2 * X := by
    dsimp only [B, X]
    linarith only [hd, hv13]
  have htwo : 0 < (2 : ℝ)^k := by positivity
  have hpow : B^k / (2 : ℝ)^k ≤ X^k := by
    apply (div_le_iff₀ htwo).2
    rw [← Real.mul_rpow hX.le (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_le_rpow hB.le (by linarith only [hBX]) hk0.le
  have hprod :
      k / (5 * (2 : ℝ)^k) * B^(k+γ/2) ≤ k * Z^(γ/2) * X^k := by
    rw [Real.rpow_add hB]
    calc
      _ = k * ((1/5 : ℝ) * B^(γ/2)) * (B^k / (2 : ℝ)^k) := by
        field_simp
        <;> ring
      _ ≤ k * Z^(γ/2) * X^k :=
        mul_le_mul (mul_le_mul_of_nonneg_left hweight hk0.le)
          hpow (by positivity) (by positivity)
  have hdiff : ‖v‖^2 - ‖w‖^2 = X - Y := by
    dsimp only [X, Y]
    ring
  obtain ⟨hv₁, hv₂⟩ := hφ (‖v‖^2) (sq_nonneg _)
  obtain ⟨hw₁, hw₂⟩ := hφ (‖w‖^2) (sq_nonneg _)
  unfold pairQ
  rw [hv₂, hw₂, hv₁, hw₁, hdiff]
  calc
    _ = (4 * Z^(γ/2) * k) *
        ((k-1)*(X^(k-2)+Y^(k-2))*‖cross v w‖^2 -
          (X^(k-1)-Y^(k-1))*(X-Y)) := by
      dsimp only [X, Y, Z]
      ring
    _ ≤ (4 * Z^(γ/2) * k) * (-(1/4) * X^k) :=
      mul_le_mul_of_nonneg_left hbr (by positivity)
    _ = -(k * Z^(γ/2) * X^k) := by ring
    _ ≤ _ := by
      rw [neg_mul]
      exact neg_le_neg hprod

end Landau
