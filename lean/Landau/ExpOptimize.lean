-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem nonlinear_exp_opt {p C : ℝ} (hp : 0 ≤ p) (hc : 1 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ r a A : ℝ, 0 < r → r ≤ 1 → 0 < a → 1 ≤ A →
      ∃ B : ℝ, 1 ≤ B ∧ ∀ H D M : ℝ, 0 < H → 0 ≤ D → 1 ≤ M →
        (∀ L : ℝ, 48 ≤ L → A * exp (-(a/2)*(L/42)^r) * M < 1/4 →
          H ≤ C * L ^ p * D + C * A * exp (-(a/2)*(L/42)^r) * M) →
        c * H / (1 + 2/a * log (B*M/min 1 H)) ^ (p/r) ≤ D := by
  have hC : 0 < C := by linarith only [hc]
  let K : ℝ := 48 * 42
  have hK : 0 < K := by norm_num [K]
  refine ⟨(2 * C * K ^ p)⁻¹, by positivity, ?_⟩
  intro r a A hr _hr1 ha hA
  have hA0 : 0 < A := by linarith only [hA]
  let B : ℝ := 8 * C * A
  have hB : 1 ≤ B := by
    calc
      (1 : ℝ) ≤ 8 * C := by linarith only [hc]
      _ ≤ B := le_mul_of_one_le_right (by positivity) hA
  refine ⟨B, hB, ?_⟩
  intro H D M hH hD hM hbound
  have hB0 : 0 < B := by linarith only [hB]
  have hM0 : 0 < M := by linarith only [hM]
  have hBM : 1 ≤ B * M :=
    hB.trans (le_mul_of_one_le_right hB0.le hM)
  let t : ℝ := min 1 H
  have ht : 0 < t := lt_min zero_lt_one hH
  have ht1 : t ≤ 1 := min_le_left _ _
  have htH : t ≤ H := min_le_right _ _
  let x : ℝ := B * M / t
  have hx : 1 ≤ x := by
    change (1 : ℝ) ≤ B * M / t
    rw [le_div_iff₀ ht, one_mul]
    exact ht1.trans hBM
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog : 0 ≤ log x := Real.log_nonneg hx
  let U : ℝ := 1 + 2 / a * log x
  have hU : 1 ≤ U :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) hlog)
  have hU0 : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hv : 1 ≤ U ^ (1 / r) :=
    Real.one_le_rpow hU (by positivity)
  have hv0 : 0 ≤ U ^ (1 / r) := zero_le_one.trans hv
  let L : ℝ := K * U ^ (1 / r)
  have hL : 48 ≤ L := by
    calc
      (48 : ℝ) ≤ K := by norm_num [K]
      _ ≤ L := le_mul_of_one_le_right hK.le hv
  have hscale : L / 42 = 48 * U ^ (1 / r) := by
    unfold L K
    ring
  have hpow : U ≤ (L / 42) ^ r := by
    calc
      U = (U ^ (1 / r)) ^ r := by
        rw [← Real.rpow_mul hU0.le, one_div, inv_mul_cancel₀ hr.ne',
          Real.rpow_one]
      _ ≤ (L / 42) ^ r := by
        refine Real.rpow_le_rpow hv0 ?_ hr.le
        rw [hscale]
        exact le_mul_of_one_le_left hv0 (by norm_num)
  have hlogbound : log x ≤ a / 2 * (L / 42) ^ r := by
    calc
      log x = a / 2 * (2 / a * log x) := by
        field_simp <;> ring
      _ ≤ a / 2 * U := by
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left zero_le_one) (by positivity)
      _ ≤ a / 2 * (L / 42) ^ r :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
  let E : ℝ := exp (-(a / 2) * (L / 42) ^ r)
  have hE : E ≤ x⁻¹ := by
    calc
      E ≤ exp (-(log x)) := by
        unfold E
        apply Real.exp_le_exp.mpr
        rw [neg_mul]
        exact neg_le_neg hlogbound
      _ = x⁻¹ := by rw [Real.exp_neg, Real.exp_log hx0]
  have hsmall : 8 * C * (A * E * M) ≤ t := by
    calc
      8 * C * (A * E * M) = E * (B * M) := by
        unfold B
        ring
      _ ≤ x⁻¹ * (B * M) :=
        mul_le_mul_of_nonneg_right hE (mul_nonneg hB0.le hM0.le)
      _ = t := by
        have hxmul : x * t = B * M := div_mul_cancel₀ _ ht.ne'
        rw [← hxmul, ← mul_assoc, inv_mul_cancel₀ hx0.ne', one_mul]
  have hcut : A * E * M < 1 / 4 := by
    by_contra! hbad
    have hmul := mul_le_mul_of_nonneg_left hbad
      (show 0 ≤ 8 * C by positivity)
    linarith only [hmul, hsmall, ht1, hc]
  have hmain := hbound L hL hcut
  change H ≤ C * L ^ p * D + C * A * E * M at hmain
  have herr : 8 * (C * A * E * M) ≤ H := by
    calc
      8 * (C * A * E * M) = 8 * C * (A * E * M) := by ring
      _ ≤ H := hsmall.trans htH
  have habsorb : H ≤ 2 * (C * L ^ p * D) := by
    linarith only [hmain, herr, hH]
  have hLp : L ^ p = K ^ p * U ^ (p / r) := by
    unfold L
    rw [Real.mul_rpow hK.le hv0, ← Real.rpow_mul hU0.le,
      show (1 / r) * p = p / r by ring]
  rw [hLp] at habsorb
  change (2 * C * K ^ p)⁻¹ * H / U ^ (p / r) ≤ D
  refine (div_le_iff₀ (show 0 < U ^ (p / r) by positivity)).2 ?_
  rw [mul_comm _ H, ← div_eq_mul_inv]
  refine (div_le_iff₀ (show 0 < 2 * C * K ^ p by positivity)).2 ?_
  calc
    H ≤ 2 * (C * (K ^ p * U ^ (p / r)) * D) := habsorb
    _ = D * U ^ (p / r) * (2 * C * K ^ p) := by ring

end Landau
