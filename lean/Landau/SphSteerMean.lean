-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SphereData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace SphereCalculus
variable {n : ℕ} {x u v : Gas n} {q g : Field n} {b : ℝ → ℝ}
variable {ι : Type} [Fintype ι] {w : ι → Gas n}

theorem steer_zero (hu : ZeroMean u) (hv : ZeroMean v) (t : ℝ) :
    ZeroMean (steer u v t) := by
  unfold ZeroMean at hu hv ⊢
  simp only [steer, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib,
    ← Finset.smul_sum, hu, hv, smul_zero, add_zero]

end SphereCalculus

end Landau
