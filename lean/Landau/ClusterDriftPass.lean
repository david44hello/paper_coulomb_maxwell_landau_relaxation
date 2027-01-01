-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection
public import Landau.SoftFluxBridge
public import Landau.SoftDriftContinuous
public import Landau.ShiftExtension
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}
open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

theorem drift_from_pairs {γ J : ℝ} {S : Flow n} (hr : radialLimit γ S)
    (hu : ContDiff ℝ ∞ u) (hk : 5 ≤ k)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), J ≤ shellTest u (drift γ ε (fun s => s^k))) :
    J ≤ shellTest u (drift γ 0 (fun s => s^k)) := by
  have hφ : ContDiff ℝ 2 (fun s : ℝ => s ^ k) :=
    (unshifted_smooth (k := k) (by linarith)).1
  obtain ⟨hgen, hlim⟩ := hr (fun s => s ^ k) hφ
  have hsq : MemLp (fun x => u x ^ 2) 2 (πN n) :=
    shell_bounded (hu.continuous.pow 2) 2
  have htest :
      Tendsto (fun ε : ℝ => shellTest u (drift γ ε (fun s => s ^ k)))
        (𝓝[>] (0 : ℝ)) (𝓝 (shellTest u (drift γ 0 (fun s => s ^ k)))) :=
    Soft.test_pairing_limit hsq hgen.2.1
      (fun ε => drift γ ε (fun s => s ^ k))
      (fun ε he => shell_bounded (Soft.drift_continuous γ he hφ) 2)
      hlim
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htest h

end Cluster

end Landau
