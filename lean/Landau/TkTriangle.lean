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

theorem triangle (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n))
    (hu : MemLp u 2 (πN n)) : distance f u ≤ distance f g + distance g u := by
  have hfg : MemLp (f - g) 2 (πN n) := hf.sub hg
  have hgu : MemLp (g - u) 2 (πN n) := hg.sub hu
  unfold distance
  rw [← ENNReal.toReal_add hfg.eLpNorm_ne_top hgu.eLpNorm_ne_top]
  apply ENNReal.toReal_mono
  · exact ENNReal.add_ne_top.mpr ⟨hfg.eLpNorm_ne_top, hgu.eLpNorm_ne_top⟩
  · rw [show f - u = (f - g) + (g - u) by abel]
    exact eLpNorm_add_le (by norm_num)

end TimeStep

end Landau
