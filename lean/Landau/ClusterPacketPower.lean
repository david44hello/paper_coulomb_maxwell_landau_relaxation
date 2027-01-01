-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection
public import Landau.ClusterPacket
public import Landau.ClusterGeometry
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

theorem packet_power_bound (h : Regime R δ a) (hf : Profile R δ a f)
    (hk : 5 ≤ k) (i : Idx n) (hi : i ∈ A) :
    shellTest (packet A f) (fun x => ‖x i‖^(2*k)) ≤ (2*R)^(2*k)*normMass (packet A f) := by
  have hk' : 0 ≤ 2*k := by linarith
  have heval : Continuous (fun x : Gas n => x i) := continuous_apply i
  have hpow : Continuous (fun x : Gas n => ‖x i‖^(2*k)) :=
    heval.norm.rpow_const (fun _ => Or.inr hk')
  have hsq : Continuous (fun x : Gas n => packet A f x ^ 2) :=
    (packet_smooth hf.smooth A).continuous.pow 2
  have hint : Integrable (fun x : Gas n => packet A f x ^ 2) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded hsq 1)
  have hprod : Integrable
      (fun x : Gas n => packet A f x ^ 2 * ‖x i‖^(2*k)) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded (hsq.mul hpow) 1)
  unfold shellTest normMass
  rw [← integral_const_mul]
  refine integral_mono hprod (hint.const_mul ((2*R)^(2*k))) ?_
  intro x
  change packet A f x ^ 2 * ‖x i‖^(2*k) ≤ (2*R)^(2*k) * packet A f x ^ 2
  by_cases hx : packet A f x = 0
  · simp [hx]
  · have hv : x i ∈ slab R δ a := (packet_bound hf A x).2 hx i hi
    have hu : ‖x i‖ ≤ 2*R := (slab_size h hv).2
    rw [mul_comm ((2*R)^(2*k))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hu hk') (sq_nonneg _)

end Cluster

end Landau
