-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.StepData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace TimeStep
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u v : Field n} {h t s : ℝ}
variable {A : ℝ → Field n → ℝ≥0∞} {U : ℝ → Flow n}

theorem comparison (hr : Resolves Q h f u) (ht : 0 < h)
    (hf : MemLp f 2 (πN n)) (hv : MemLp v 2 (πN n)) (hq : Q v ≠ ⊤) :
    distance u f ^ 2 + h * (Q u).toReal + distance v u ^ 2 ≤
      distance v f ^ 2 + h * (Q v).toReal := by
  have hsq {a b : Field n} (ha : MemLp a 2 (πN n)) (hb : MemLp b 2 (πN n)) :
      eLpNorm (a - b) 2 (πN n) ^ 2 ≠ ⊤ := by
    have hab : eLpNorm (a - b) 2 (πN n) ≠ ⊤ :=
      (ha.sub hb).eLpNorm_lt_top.ne
    rw [pow_two]
    exact ENNReal.mul_ne_top hab hab
  have hmul (w : Field n) (hw : Q w ≠ ⊤) :
      ENNReal.ofReal h * Q w ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw
  have hfin : objective Q h f v ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hsq hv hf, hmul v hq⟩
  have hle := ENNReal.toReal_mono hfin (hr.2.2 v hv)
  rw [ENNReal.toReal_add hr.2.1 (hsq hv hr.1)] at hle
  unfold objective at hle
  rw [ENNReal.toReal_add (hsq hr.1 hf) (hmul u (hr.finite_form ht)),
      ENNReal.toReal_add (hsq hv hf) (hmul v hq)] at hle
  simpa only [distance, ENNReal.toReal_pow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ht.le] using hle

end TimeStep

end Landau
