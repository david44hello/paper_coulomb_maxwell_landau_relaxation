-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ActProject

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- The action on a sum of two gas configurations. -/
private lemma act_add_pair {n : ℕ} (U : ParticleOp n) (x y : Gas n) :
    act U (x + y) = act U x + act U y := by
  have h := act_linear U x y 1
  simpa only [one_smul] using h

/-- The action on one scaled row along a fixed spatial axis. -/
private lemma act_scaled_axis {n : ℕ} (U : ParticleOp n) (r : ℝ) (z : V) (b : Row n) :
    act U (fun i => (r * b i) • z) = fun i => (r * (U b) i) • z := by
  have h := act_axis U z (r • b)
  simpa only [map_smul, PiLp.smul_apply, smul_eq_mul] using h

/-- The assembled configuration as a sum of its three axis contributions. -/
private lemma assemble_split {n : ℕ} (C : Spectrum) (u v w : Row n) :
    assemble C u v w =
      ((fun i => (√(Count n * C.first) * u i) • C.e 0 : Gas n) +
        (fun i => (√(Count n * C.second) * v i) • C.e 1 : Gas n)) +
        (fun i => (√(Count n * C.third) * w i) • C.e 2 : Gas n) := rfl

theorem act_assemble {n : ℕ} (C : Spectrum) (U : ParticleOp n) (u v w : Row n) :
    act U (assemble C u v w) = assemble C (U u) (U v) (U w) := by
  rw [assemble_split C u v w, assemble_split C (U u) (U v) (U w),
    act_add_pair, act_add_pair, act_scaled_axis, act_scaled_axis, act_scaled_axis]

end Landau
