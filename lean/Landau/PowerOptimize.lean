-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem nonlinear_power_opt {p r C : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (hc : 1 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ H D M : ℝ, 0 < H → 0 ≤ D → 1 ≤ M →
      (∀ L : ℝ, 48 ≤ L → 42 ^ r * L ^ (-r) * M < 1/4 →
        H ≤ C * L ^ p * D + C * 42 ^ r * L ^ (-r) * M) →
      c * H * (min 1 H)^(p/r) / M^(p/r) ≤ D := by
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hc
  have h8 : 1 ≤ 8 * C := by linarith
  have h8pos : 0 < 8 * C := by positivity
  let K : ℝ := 48 * 42 * (8 * C) ^ (1 / r)
  have hK : 48 ≤ K := by
    have hpow := Real.one_le_rpow h8 (show 0 ≤ 1 / r by positivity)
    unfold K
    linarith only [hpow]
  have hKpos : 0 < K := by linarith only [hK]
  have hKp : 0 < K ^ p := Real.rpow_pos_of_pos hKpos _
  refine ⟨1 / (2 * C * K ^ p), by positivity, ?_⟩
  intro H D M hH hD hM h
  let m : ℝ := min 1 H
  have hm : 0 < m := lt_min zero_lt_one hH
  have hm1 : m ≤ 1 := min_le_left _ _
  have hmH : m ≤ H := min_le_right _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let X : ℝ := M / m
  have hX : 1 ≤ X := by
    unfold X
    rw [le_div_iff₀ hm, one_mul]
    exact hm1.trans hM
  have hXpos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hXm : X * m = M := div_mul_cancel₀ M hm.ne'
  let L : ℝ := K * X ^ (1 / r)
  have hL : 48 ≤ L := by
    calc
      48 ≤ K := hK
      _ = K * 1 := (mul_one K).symm
      _ ≤ L := mul_le_mul_of_nonneg_left
        (Real.one_le_rpow hX (show 0 ≤ 1 / r by positivity)) hKpos.le
  have hLpos : 0 < L := by linarith only [hL]
  have hroot (x : ℝ) (hx : 0 < x) : (x ^ (1 / r)) ^ r = x := by
    rw [← Real.rpow_mul hx.le, div_mul_cancel₀ _ hr.ne', Real.rpow_one]
  have hKr : K ^ r = (48 * 42 : ℝ) ^ r * (8 * C) := by
    unfold K
    rw [Real.mul_rpow (show (0 : ℝ) ≤ 48 * 42 by norm_num)
      (Real.rpow_pos_of_pos h8pos (1 / r)).le, hroot _ h8pos]
  have hLr : L ^ r = (48 * 42 : ℝ) ^ r * (8 * C) * X := by
    unfold L
    rw [Real.mul_rpow hKpos.le (Real.rpow_pos_of_pos hXpos (1 / r)).le,
      hKr, hroot _ hXpos]
  have h42 : (42 : ℝ) ^ r ≤ (48 * 42 : ℝ) ^ r :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) hr.le
  have hbound : 42 ^ r * (8 * C) * M ≤ m * L ^ r := by
    calc
      42 ^ r * (8 * C) * M ≤ (48 * 42 : ℝ) ^ r * (8 * C) * M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h42 h8pos.le) hMpos.le
      _ = m * L ^ r := by
        rw [hLr, mul_comm m, mul_assoc _ X m, hXm]
  let T : ℝ := 42 ^ r * L ^ (-r) * M
  have hT : T ≤ m / (8 * C) := by
    apply (le_div_iff₀ h8pos).2
    calc
      T * (8 * C) = (42 ^ r * (8 * C) * M) / L ^ r := by
        unfold T
        rw [Real.rpow_neg hLpos.le, div_eq_mul_inv]
        ring
      _ ≤ m := (div_le_iff₀ (Real.rpow_pos_of_pos hLpos r)).2 hbound
  have hTquarter : T < 1 / 4 := by
    apply lt_of_le_of_lt hT
    rw [div_lt_iff₀ h8pos]
    linarith only [hm1, hc]
  have hTC : C * 42 ^ r * L ^ (-r) * M ≤ H / 8 := by
    have htm : T * (8 * C) ≤ H :=
      ((le_div_iff₀ h8pos).mp hT).trans hmH
    calc
      C * 42 ^ r * L ^ (-r) * M = T * (8 * C) / 8 := by
        unfold T
        ring
      _ ≤ H / 8 := div_le_div_of_nonneg_right htm (by norm_num)
  have habs : H ≤ 2 * C * L ^ p * D := by
    have hmain := h L hL hTquarter
    calc
      H ≤ 2 * (C * L ^ p * D) := by
        linarith only [hH, hmain, hTC]
      _ = 2 * C * L ^ p * D := by ring
  have hLp : L ^ p = K ^ p * (M ^ (p / r) / m ^ (p / r)) := by
    unfold L
    rw [Real.mul_rpow hKpos.le (Real.rpow_pos_of_pos hXpos (1 / r)).le,
      ← Real.rpow_mul hXpos.le, show 1 / r * p = p / r by ring]
    unfold X
    rw [Real.div_rpow hMpos.le hm.le]
  have hmp : 0 < m ^ (p / r) := Real.rpow_pos_of_pos hm _
  have hMp : 0 < M ^ (p / r) := Real.rpow_pos_of_pos hMpos _
  have heq :
      1 / (2 * C * K ^ p) * H * m ^ (p / r) / M ^ (p / r) =
        H / (2 * C * L ^ p) := by
    rw [hLp]
    field_simp <;> ring
  change 1 / (2 * C * K ^ p) * H * m ^ (p / r) / M ^ (p / r) ≤ D
  rw [heq]
  apply (div_le_iff₀ (show 0 < 2 * C * L ^ p by positivity)).2
  rw [mul_comm D]
  exact habs

end Landau
