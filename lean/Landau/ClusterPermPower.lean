-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs
public import Landau.AverageRadial

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

theorem candidate_mean {F : Field n} (hf : Good F) (hk : 5 ≤ k) :
    (∫ x, F x * meanPower k x ∂πN n) = moment (πN n) F k := by
  have hk0 : 0 ≤ k := by linarith
  have hφ : Continuous (fun s : ℝ => s ^ k) :=
    continuous_id.rpow_const (fun _ => Or.inr hk0)
  have hpow (v : V) : (‖v‖ ^ (2 : ℕ)) ^ k = ‖v‖ ^ (2 * k) := by
    rw [Real.rpow_mul (norm_nonneg v), Real.rpow_two]
  simpa only [pairing, radial, meanPower, moment, hpow] using
    (pairing_radial hf hφ)

end Cluster

end Landau
