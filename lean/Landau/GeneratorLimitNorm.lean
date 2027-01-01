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

theorem step_norm {a b c : Field n} (ha : MemLp a 2 (πN n))
    (hb : MemLp b 2 (πN n)) (hc : MemLp c 2 (πN n)) (hh : 0 < h) (he : 0 < η)
    (h1 : eLpNorm a 2 (πN n) ≤ ENNReal.ofReal η)
    (h2 : eLpNorm b 2 (πN n) ≤ ENNReal.ofReal η)
    (h3 : eLpNorm c 2 (πN n) ≤ ENNReal.ofReal (2*η)) :
    eLpNorm (h • (a+b+c)) 2 (πN n) ≤ ENNReal.ofReal (h*(4*η)) := by
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hab : eLpNorm (a + b) 2 (πN n) ≤ ENNReal.ofReal (2 * η) := by
    calc
      eLpNorm (a + b) 2 (πN n)
          ≤ eLpNorm a 2 (πN n) + eLpNorm b 2 (πN n) :=
        eLpNorm_add_le hp
      _ ≤ ENNReal.ofReal η + ENNReal.ofReal η := add_le_add h1 h2
      _ = ENNReal.ofReal (2 * η) := by
        rw [← ENNReal.ofReal_add he.le he.le, two_mul]
  have hsum : eLpNorm (a + b + c) 2 (πN n) ≤ ENNReal.ofReal (4 * η) := by
    have hη : 0 ≤ 2 * η := by positivity
    calc
      eLpNorm (a + b + c) 2 (πN n)
          ≤ eLpNorm (a + b) 2 (πN n) + eLpNorm c 2 (πN n) :=
        eLpNorm_add_le hp
      _ ≤ ENNReal.ofReal (2 * η) + ENNReal.ofReal (2 * η) := add_le_add hab h3
      _ = ENNReal.ofReal (4 * η) := by
        rw [← ENNReal.ofReal_add hη hη]
        congr 1
        ring
  rw [eLpNorm_const_smul, ENNReal.ofReal_mul hh.le]
  have hnorm : ‖h‖ₑ = ENNReal.ofReal h := by
    change (↑‖h‖₊ : ℝ≥0∞) = ENNReal.ofReal h
    rw [← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal ‖h‖ = ENNReal.ofReal h
    rw [Real.norm_eq_abs, abs_of_pos hh]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

end GeneratorLimit

end Landau
