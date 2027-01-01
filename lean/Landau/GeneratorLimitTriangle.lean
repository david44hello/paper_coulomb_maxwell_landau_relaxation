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

theorem triangle {a b c : Field n} {A B : ℝ}
    (ha : MemLp a 2 (πN n)) (hb : MemLp b 2 (πN n)) (hc : MemLp c 2 (πN n))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : eLpNorm (a-b) 2 (πN n) ≤ ENNReal.ofReal A)
    (h2 : eLpNorm (b-c) 2 (πN n) ≤ ENNReal.ofReal B) :
    eLpNorm (a-c) 2 (πN n) ≤ ENNReal.ofReal (A+B) := by
  rw [← sub_add_sub_cancel a b c, ENNReal.ofReal_add hA hB]
  calc
    eLpNorm ((a-b) + (b-c)) 2 (πN n) ≤
        eLpNorm (a-b) 2 (πN n) + eLpNorm (b-c) 2 (πN n) :=
      eLpNorm_add_le (by norm_num)
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal B := add_le_add h1 h2

end GeneratorLimit

end Landau
