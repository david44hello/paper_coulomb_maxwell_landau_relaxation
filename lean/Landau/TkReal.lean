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

theorem near_iff {W : ℝ → Field n} (hf : MemLp f 2 (πN n))
    (hw : ∀ ε ∈ Ioc (0:ℝ) 1, MemLp (W ε) 2 (πN n)) :
    Close W f ↔ Tendsto (fun ε => eLpNorm (W ε - f) 2 (πN n)) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro h
    have ht := (ENNReal.continuous_ofReal.tendsto 0).comp h.2
    rw [ENNReal.ofReal_zero] at ht
    refine ht.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε he
    exact ENNReal.ofReal_toReal (((hw ε he).sub hf).eLpNorm_ne_top)
  · intro h
    refine ⟨hw,?_⟩
    simpa only [ENNReal.toReal_zero, Function.comp_def, distance] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

end TimeStep

end Landau
