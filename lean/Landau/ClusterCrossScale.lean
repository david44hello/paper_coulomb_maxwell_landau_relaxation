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

theorem thickness_cost (ha : 0 < α) (ha' : α ≤ 1) (hk : kStar α < k) (hr : 100 ≤ R) :
    admixture k R * ((thickness α k R)^(-α) / (thickness α k R)^2) ≤ R^4 ∧
    admixture k R * ((thickness α k R)^2)⁻¹ ≤ R^2 := by
  have hR : 0 < R := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hd : 0 < 2 + α := by linarith
  have hk' : 4 < (k - 1) * α := by
    apply (div_lt_iff₀ ha).mp
    unfold kStar at hk
    linarith
  let t := (2*k+2)/(2+α)
  have ht : t * (2+α) = 2*k+2 := by
    exact div_mul_cancel₀ (2*k+2) hd.ne'
  have htk : t ≤ k := by
    change (2*k+2)/(2+α) ≤ k
    apply (div_le_iff₀ hd).mpr
    linarith only [hk', ha]
  have hth : thickness α k R = R ^ (-t) := rfl
  have hs : (thickness α k R)^2 = R ^ (-t * 2) := by
    rw [hth, Real.rpow_mul hR.le, Real.rpow_two]
  rw [hs, hth, admixture, ← Real.rpow_mul hR.le]
  constructor
  · have he : -(2*k-2) + (-t * (-α) - -t * 2) = (2:ℝ) + 2 := by
      linarith only [ht]
    rw [← Real.rpow_sub hR, ← Real.rpow_add hR, he, Real.rpow_add hR,
      Real.rpow_two]
    apply le_of_eq
    ring
  · rw [← Real.rpow_neg hR.le, ← Real.rpow_add hR, ← Real.rpow_two R]
    apply Real.rpow_le_rpow_of_exponent_le hR1
    linarith only [htk]

end Cluster

end Landau
