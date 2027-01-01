-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection
public import Landau.SoftByParts
public import Landau.ClusterPacket
public import Landau.ClusterPacketDiff
public import Landau.ShiftExtension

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

theorem free_drift_zero {i j : Idx n} (hi : i ∉ A) (hj : j ∉ A)
    (hf : Profile R δ a f) (hk : 5 ≤ k) (he : 0 < ε) (α : ℝ) :
    shellTest (packet A f) (fun x => changeQ α ε k (x i) (x j)) = 0 := by
  have hu : ContDiff ℝ ∞ (packet A f) := packet_smooth hf.smooth A
  have hφ : ContDiff ℝ 2 (fun s : ℝ => s ^ k) :=
    (unshifted_smooth (k := k) (by linarith)).1
  have hrot (x : Gas n) (b : Fin 3) :
      rotation (packet A f) i j x b = 0 := by
    rw [← rotation_speed i j b x (packet A f)]
    unfold pairDirection pushPair
    rw [map_sub, packet_deriv hf.smooth A i x, packet_deriv hf.smooth A j x,
      if_neg hi, if_neg hj, sub_zero]
  let g : Fin 3 → Field n := fun b x =>
    Count n * along (pairDirection i j b)
      (Soft.tested (-2-α) ε (fun s => s ^ k) (packet A f) i j b) x
  have hg (b : Fin 3) : Integrable (g b) (πN n) :=
    (Soft.tested_smooth hu hφ (-2-α) he i j b).2
  have hz (b : Fin 3) : (∫ x, g b x ∂πN n) = 0 := by
    have hd := Soft.invariant_derivative i j b (s := Set.univ)
      MeasurableSet.univ (fun _ => rfl)
      (Soft.tested_smooth hu hφ (-2-α) he i j b).1
    rw [Measure.restrict_univ] at hd
    dsimp only [g]
    rw [integral_const_mul, hd, mul_zero]
  unfold shellTest
  calc
    _ = (∫ x, ∑ b, g b x ∂πN n) := by
      apply integral_congr_ae
      filter_upwards with x
      simpa only [g, changeQ, hrot x, zero_mul, Finset.sum_const_zero,
        mul_zero, add_zero] using
        (Soft.pair_boundary hu hφ (-2-α) he x i j).symm
    _ = ∑ b, ∫ x, g b x ∂πN n := by
      apply integral_finsetSum
      intro b _
      exact hg b
    _ = 0 := Finset.sum_eq_zero (fun b _ => hz b)

end Cluster

end Landau
