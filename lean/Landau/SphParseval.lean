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

theorem dot_resolution (hw : Law w) (p r : Gas n) :
    ∑ i, dot (w i) p * dot (w i) r = dot p (center r) := by
  change (∑ i, dot (w i) p * dot (w i) r) = dual p (center r)
  rw [← hw.2.1 r, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : dot (w i) p = dual p (w i) := by
    change (∑ j, inner ℝ (w i j) (p j)) = ∑ j, inner ℝ (p j) (w i j)
    exact Finset.sum_congr rfl fun j _ => real_inner_comm _ _
  rw [map_smul, smul_eq_mul, h, mul_comm]

end SphereCalculus

end Landau
