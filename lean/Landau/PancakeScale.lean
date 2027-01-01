-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Geometry
public import Landau.Balance
public import Landau.ExpPoint

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- The small cluster radius in Proposition 4.5, and the mass of the mixture. -/
def thickness (α k R : ℝ) := R ^ (-((2*k+2)/(2+α)))
def admixture (k R : ℝ) := R ^ (-(2*k-2))

theorem pancake_scaling {α k R : ℝ} (ha : 0 < α) (ha' : α ≤ 1)
    (hk : kStar α < k) (hr : 0 < R) :
    admixture k R * R^(2*k-2) = 1 ∧
    R^(-4:ℝ) * (thickness α k R)^(-α) = R^(2*α*(k-kStar α)/(2+α)) ∧
    admixture k R * R^(-4:ℝ) * (thickness α k R)^(-(2+α)) = 1 ∧
    Tendsto (fun r : ℝ => r^(2*α*(k-kStar α)/(2+α))) atTop atTop := by
  have hp : 0 < 2+α := by linarith
  refine ⟨?_, ?_, ?_, (cluster_power ha ha' hk).2.2⟩
  · rw [admixture, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
  · rw [thickness, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 1
    unfold kStar
    field_simp <;> ring
  · rw [admixture,thickness,← Real.rpow_mul hr.le, ← Real.rpow_add hr, ← Real.rpow_add hr]
    rw [show -(2*k-2)+(-4) + -((2*k+2)/(2+α)) * -(2+α) = 0 by field_simp <;> ring,
      Real.rpow_zero]

end Landau
