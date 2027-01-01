-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.DualityDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Duality

variable {f a b : V → ℝ} {K L ε r : ℝ} {μ ν : Measure V}

theorem log_test_data (hf : Normalized f) (n : ℕ) :
    Measurable (logTest f n) ∧ Below n (logTest f n) ∧
    ∀ v, 0 ≤ f v →
      maxwellian v * exp (logTest f n v) ≤ f v + exp (-(n:ℝ)) * maxwellian v := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnn : -(n : ℝ) ≤ (n : ℝ) := (neg_nonpos.mpr hn).trans hn
  refine ⟨?_, ?_, ?_⟩
  · have hm : Measurable maxwellian := nontrivial_gaussian.1.density.meas
    have hs : MeasurableSet {v : V | 0 < f v} :=
      measurableSet_lt measurable_const hf.density.meas
    have hlog : Measurable (fun v : V => log (f v / maxwellian v)) :=
      (hf.density.meas.div hm).log
    have ht : Continuous (trim (n : ℝ)) := by
      unfold trim
      fun_prop
    have hc : Measurable (fun v : V => trim (n : ℝ) (log (f v / maxwellian v))) :=
      ht.measurable.comp hlog
    unfold logTest
    exact Measurable.ite hs hc measurable_const
  · intro v
    rw [abs_le]
    unfold logTest trim
    split
    · exact ⟨le_max_left _ _, max_le hnn (min_le_left _ _)⟩
    · exact ⟨le_rfl, hnn⟩
  · intro v hv
    have hm : 0 < maxwellian v := by
      unfold maxwellian
      exact mul_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _)
        (Real.exp_pos _)
    have hlow : maxwellian v * exp (-(n : ℝ)) ≤
        f v + exp (-(n : ℝ)) * maxwellian v := by
      rw [mul_comm (maxwellian v)]
      exact le_add_of_nonneg_left hv
    by_cases hp : 0 < f v
    · rw [logTest, if_pos hp, trim]
      rcases le_total (min (n : ℝ) (log (f v / maxwellian v))) (-(n : ℝ)) with h | h
      · rw [max_eq_left h]
        exact hlow
      · rw [max_eq_right h]
        calc
          _ ≤ maxwellian v * exp (log (f v / maxwellian v)) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (min_le_right _ _)) hm.le
          _ = f v := by
            rw [Real.exp_log (div_pos hp hm), mul_comm, div_mul_cancel₀ _ hm.ne']
          _ ≤ f v + exp (-(n : ℝ)) * maxwellian v :=
            le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le hm.le)
    · rw [logTest, if_neg hp]
      exact hlow

end Duality

end Landau
