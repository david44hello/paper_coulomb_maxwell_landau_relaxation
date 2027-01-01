-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

theorem ball_measure :
    ∃ C : ℝ, 0 < C ∧ ∀ z : V, ∀ d : ℝ, 0 < d →
      volume.real (Metric.ball z d) ≤ C * d^3 := by
  refine ⟨(volume (Metric.ball (0 : V) 1)).toReal + 1,
    add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one, ?_⟩
  intro z d hd
  have hdim : Module.finrank ℝ V = 3 := by
    simp [V]
  change (volume (Metric.ball z d)).toReal ≤ _
  rw [Measure.addHaar_ball] <;> try positivity
  simp only [hdim, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hd.le, ENNReal.toReal_ofReal (pow_nonneg hd.le 3)]
  linarith only [pow_pos hd 3]

end Cluster

end Landau
