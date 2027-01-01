-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Power optimization with an explicit lower cutoff. -/
theorem power_cut {r p C b : ℝ} (hr : 0 < r) (hp : 0 ≤ p)
    (hc : 1 ≤ C) (hb : 1 ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ H D M : ℝ, 0 < H → 0 ≤ D → H ≤ M →
      (∀ L : ℝ, 48 ≤ L → H ≤ C * L ^ p * D + C * b ^ r * L ^ (-r) * M) →
      c * H ^ (1 + p/r) / M ^ (p/r) ≤ D := by
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hc
  have hb0 : 0 < b := lt_of_lt_of_le zero_lt_one hb
  have h2C : 1 ≤ 2 * C := by linarith
  have hroot : 1 ≤ (2 * C) ^ (1 / r) :=
    Real.one_le_rpow h2C (by positivity)
  have hrr : 1 / r * r = 1 := div_mul_cancel₀ 1 hr.ne'
  let K : ℝ := 48 * b * (2 * C) ^ (1 / r)
  have h48b : 48 ≤ 48 * b := by linarith
  have hK48 : 48 ≤ K := by
    dsimp only [K]
    exact h48b.trans (le_mul_of_one_le_right (by positivity) hroot)
  have hK : 0 < K := by linarith
  have hKpow : b ^ r * (2 * C) ≤ K ^ r := by
    dsimp only [K]
    rw [Real.mul_rpow (show 0 ≤ 48 * b by positivity)
          (show 0 ≤ (2 * C) ^ (1 / r) by positivity),
        ← Real.rpow_mul (show 0 ≤ 2 * C by positivity),
        hrr, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hb0.le (show b ≤ 48 * b by linarith) hr.le)
      (by positivity)
  refine ⟨1 / (2 * C * K ^ p), by positivity, ?_⟩
  intro H D M hH hD hHM hcut
  have hM : 0 < M := lt_of_lt_of_le hH hHM
  have hratio : 1 ≤ M / H := (one_le_div hH).2 hHM
  have hratio0 : 0 < M / H := by positivity
  let L : ℝ := K * (M / H) ^ (1 / r)
  have hL48 : 48 ≤ L := by
    dsimp only [L]
    exact hK48.trans (le_mul_of_one_le_right hK.le
      (Real.one_le_rpow hratio (by positivity)))
  have hL : 0 < L := by linarith
  have hLr : L ^ r = K ^ r * (M / H) := by
    dsimp only [L]
    rw [Real.mul_rpow hK.le (show 0 ≤ (M / H) ^ (1 / r) by positivity),
        ← Real.rpow_mul hratio0.le, hrr, Real.rpow_one]
  have hKr : 0 < K ^ r := by positivity
  have herr : C * b ^ r * L ^ (-r) * M ≤ H / 2 := by
    calc
      C * b ^ r * L ^ (-r) * M =
          (b ^ r * (2 * C) / K ^ r) * (H / 2) := by
            rw [Real.rpow_neg hL.le, hLr]
            field_simp <;> ring
      _ ≤ 1 * (H / 2) :=
        mul_le_mul_of_nonneg_right ((div_le_one hKr).2 hKpow)
          (by positivity)
      _ = H / 2 := one_mul _
  have hmain : H ≤ 2 * C * L ^ p * D := by
    linarith only [hcut L hL48, herr]
  have hpr : 1 / r * p = p / r := by
    rw [one_div, mul_comm, div_eq_mul_inv]
  have hLp : L ^ p = K ^ p * (M ^ (p / r) / H ^ (p / r)) := by
    dsimp only [L]
    rw [Real.mul_rpow hK.le (show 0 ≤ (M / H) ^ (1 / r) by positivity),
        ← Real.rpow_mul hratio0.le, hpr, Real.div_rpow hM.le hH.le]
  calc
    1 / (2 * C * K ^ p) * H ^ (1 + p / r) / M ^ (p / r) =
        H / (2 * C * L ^ p) := by
          rw [Real.rpow_add hH, Real.rpow_one, hLp]
          field_simp <;> ring
    _ ≤ D := by
      apply (div_le_iff₀ (show 0 < 2 * C * L ^ p by positivity)).2
      rw [mul_comm D]
      exact hmain

end Landau
