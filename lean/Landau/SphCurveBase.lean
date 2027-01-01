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

theorem curve_base (hu : 0 < dot u u) (v x : Gas n) : curve u v 0 x = x := by
  have h₀ : steer u v 0 = u := by
    simp [steer]
  have hdot : dot u (reflect u x) = -dot u x := by
    change dual u (x - (2 * dot u x / dot u u) • u) = -dot u x
    rw [map_sub, map_smul, smul_eq_mul]
    change dot u x - (2 * dot u x / dot u u) * dot u u = -dot u x
    rw [div_mul_cancel₀ _ hu.ne']
    ring
  have hc : 2 * dot u (reflect u x) / dot u u = -(2 * dot u x / dot u u) := by
    rw [hdot]
    ring
  rw [curve, h₀]
  change reflect u x - (2 * dot u (reflect u x) / dot u u) • u = x
  rw [hc, neg_smul, sub_neg_eq_add, reflect, sub_add_cancel]

end SphereCalculus

end Landau
