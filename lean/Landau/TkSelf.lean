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

theorem distance_self (f : Field n) : distance f f = 0 ∧
    ∀ g : Field n, distance f g = distance g f ∧ 0 ≤ distance f g := by
  refine ⟨by simp [distance],fun g => ⟨?_,ENNReal.toReal_nonneg⟩⟩
  unfold distance
  rw [← neg_sub g f,eLpNorm_neg]

end TimeStep

end Landau
