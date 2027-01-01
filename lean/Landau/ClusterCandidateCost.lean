-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterConstruction
public import Landau.ClusterCostConvex
public import Landau.ClusterScaleCost
public import Landau.ClusterScaleFactor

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

theorem candidate_cost (h : Regime R (thickness α k R) a)
    (hf : Profile R (thickness α k R) a f) (hA : Group R A)
    (ha : 0 < α) (ha' : α ≤ 1) (hk : kStar α < k)
    (hp : 0 < admixture k R) (hp' : admixture k R < 1)
    (hZ : 0 < normMass (packet A f)) {C : ℝ} (hC : 0 < C)
    (hb : cost (-2-α) (rotation (packet A f)) ≤ ENNReal.ofReal
      (2 / (Count n * (Count n-1)) *
      ((A.card:ℝ)^2 * (C*normMass (packet A f)*((thickness α k R)^(-α) / (thickness α k R)^2)) +
        2*A.card*Count n*(C*normMass (packet A f)*((thickness α k R)^2)⁻¹)))) :
    production (-2-α) (candidate A f (admixture k R)) ≤ ENNReal.ofReal C := by
  have hu := packet_smooth hf.smooth A
  have hm := mix_cost (scaled_root_data hu hZ).1 hp hp' (-2-α)
  rw [scale_cost hu hZ (-2-α)] at hm
  have hs := ENNReal.ofReal_le_ofReal
    (angular_size_control ha ha' hk h.large hC hA hZ)
  rw [ENNReal.ofReal_mul hp.le,
    ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)] at hs
  unfold candidate normalizedRoot
  refine hm.trans (le_trans ?_ hs)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by positivity)) (by positivity)

end Cluster

end Landau
