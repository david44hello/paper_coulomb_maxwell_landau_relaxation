-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SquareFields
public import Landau.Pairing

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace GeneratorLimit

variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S U : Flow n} {f g G : Field n} {t s h η : ℝ}

theorem step_divide (ht : 0 < t) (he : 0 < η)
    (hb : eLpNorm (S t f - f - t • g) 2 (πN n) ≤ ENNReal.ofReal (t*(5*η))) :
    eLpNorm (stepError S f g t) 2 (πN n) ≤ ENNReal.ofReal (5*η) := by
  have hstep : stepError S f g t = t⁻¹ • (S t f - f - t • g) := by
    simp only [stepError, smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hnorm : ‖t⁻¹‖ₑ = ENNReal.ofReal ‖t⁻¹‖ := by
    change (↑‖t⁻¹‖₊ : ℝ≥0∞) = ENNReal.ofReal (↑‖t⁻¹‖₊ : ℝ)
    rw [ENNReal.ofReal_coe_nnreal]
  rw [hstep, eLpNorm_const_smul, hnorm, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ht)]
  calc
    _ ≤ ENNReal.ofReal t⁻¹ * ENNReal.ofReal (t * (5 * η)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ENNReal.ofReal (5 * η) := by
      rw [← ENNReal.ofReal_mul (inv_pos.mpr ht).le, ← mul_assoc,
        inv_mul_cancel₀ ht.ne', one_mul]

end GeneratorLimit

end Landau
