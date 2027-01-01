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

theorem initial_energy (hf : MemLp f 2 (πN n)) (ht : 0 < h)
    (hz : Q (fun _ => 1) = 0) (hr : Resolves Q h f u) :
    Q u ≠ ⊤ ∧ (Q u).toReal ≤ distance (fun _ => 1) f ^ 2 / h := by
  refine ⟨hr.finite_form ht, ?_⟩
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hone : MemLp (fun _ : Gas n => (1 : ℝ)) 2 (πN n) :=
    memLp_const (1 : ℝ)
  have hmin := hr.minimum (fun _ => 1) hone
  unfold objective at hmin
  rw [hz, mul_zero, add_zero] at hmin
  have hbound : ENNReal.ofReal h * Q u ≤
      eLpNorm ((fun _ : Gas n => (1 : ℝ)) - f) 2 (πN n) ^ 2 := by
    exact (le_add_of_nonneg_left bot_le).trans hmin
  have hfin := (hone.sub hf).eLpNorm_lt_top.ne
  rw [pow_two] at hbound
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin hfin) hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le,
    ENNReal.toReal_mul] at hreal
  apply (le_div_iff₀ ht).2
  rw [mul_comm (Q u).toReal h, pow_two]
  exact hreal

end TimeStep

end Landau
