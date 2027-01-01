-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Uniform prefactor independent of the temperature, tail exponent and tail multiplier. -/
theorem exponential_cut {p C b : ℝ} (hp : 0 ≤ p) (hc : 1 ≤ C) (hb : 1 ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ r a A : ℝ, 0 < r → r ≤ 1 → 0 < a → 1 ≤ A →
      ∃ B : ℝ, 1 ≤ B ∧ ∀ H D M : ℝ, 0 < H → 0 ≤ D → H ≤ M →
        (∀ L : ℝ, 48 ≤ L →
          H ≤ C * L ^ p * D + C * A * exp (-(a/2)*(L/b)^r) * M) →
        c * H / (1 + 2/a * log (B*M/H)) ^ (p/r) ≤ D := by
  have hC : 0 < C := by linarith
  have hb0 : 0 < b := by linarith
  have hbase : 0 < (48 * b) ^ p := by positivity
  refine ⟨1 / (2 * C * (48 * b) ^ p), by positivity, ?_⟩
  intro r a A hr hr1 ha hA
  have hA0 : 0 < A := by linarith
  let B : ℝ := 2 * C * A
  have hB : 1 ≤ B := by
    calc
      1 ≤ 2 * C := by linarith
      _ ≤ 2 * C * A := le_mul_of_one_le_right (by positivity) hA
  refine ⟨B, hB, ?_⟩
  intro H D M hH hD hHM hcut
  have hM : 0 < M := lt_of_lt_of_le hH hHM
  have hB0 : 0 < B := by linarith
  have hBM : H ≤ B * M :=
    hHM.trans (le_mul_of_one_le_left hM.le hB)
  have hratio : 1 ≤ B * M / H := by
    apply (le_div_iff₀ hH).2
    simpa using hBM
  have hratio0 : 0 < B * M / H := by positivity
  have hlog : 0 ≤ log (B * M / H) := Real.log_nonneg hratio
  let U : ℝ := 1 + 2 / a * log (B * M / H)
  have hU : 1 ≤ U := by
    dsimp only [U]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) hlog)
  have hU0 : 0 < U := by linarith
  have hroot : 1 ≤ U ^ (1 / r) :=
    Real.one_le_rpow hU (by positivity)
  let L : ℝ := 48 * b * U ^ (1 / r)
  have hL : 48 ≤ L := by
    calc
      48 ≤ 48 * b := by linarith
      _ ≤ 48 * b * U ^ (1 / r) :=
        le_mul_of_one_le_right (by positivity) hroot
  have hscale : U ^ (1 / r) ≤ L / b := by
    apply (le_div_iff₀ hb0).2
    dsimp only [L]
    calc
      U ^ (1 / r) * b = b * U ^ (1 / r) := mul_comm _ _
      _ ≤ 48 * b * U ^ (1 / r) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hpow : U ≤ (L / b) ^ r := by
    calc
      U = (U ^ (1 / r)) ^ r := by
        rw [← Real.rpow_mul hU0.le, div_mul_cancel₀ _ hr.ne', Real.rpow_one]
      _ ≤ (L / b) ^ r :=
        Real.rpow_le_rpow (by positivity) hscale hr.le
  have hneg : -(a / 2) * (L / b) ^ r ≤ -log (B * M / H) := by
    calc
      -(a / 2) * (L / b) ^ r ≤ -(a / 2) * U :=
        mul_le_mul_of_nonpos_left hpow (by linarith)
      _ = -(a / 2) - log (B * M / H) := by
        dsimp only [U]
        field_simp <;> ring
      _ ≤ -log (B * M / H) := by linarith
  have hexp : exp (-(a / 2) * (L / b) ^ r) ≤ H / (B * M) := by
    calc
      exp (-(a / 2) * (L / b) ^ r) ≤ exp (-log (B * M / H)) :=
        Real.exp_le_exp.mpr hneg
      _ = H / (B * M) := by
        rw [Real.exp_neg, Real.exp_log hratio0, inv_div]
  have htail : C * A * exp (-(a / 2) * (L / b) ^ r) * M ≤ H / 2 := by
    calc
      C * A * exp (-(a / 2) * (L / b) ^ r) * M
          ≤ C * A * (H / (B * M)) * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp (by positivity)) hM.le
      _ = H / 2 := by
        dsimp only [B]
        field_simp <;> ring
  have hmain : H / 2 ≤ C * L ^ p * D := by
    linarith only [hcut L hL, htail]
  have hLp : L ^ p = (48 * b) ^ p * U ^ (p / r) := by
    dsimp only [L]
    rw [Real.mul_rpow (by positivity : 0 ≤ 48 * b)
          (by positivity : 0 ≤ U ^ (1 / r)),
        ← Real.rpow_mul hU0.le,
        show (1 / r) * p = p / r by ring]
  rw [hLp] at hmain
  have hUp : 0 < U ^ (p / r) := by positivity
  change (1 / (2 * C * (48 * b) ^ p)) * H / U ^ (p / r) ≤ D
  field_simp
  linarith only [hmain]

end Landau
