-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelReindex
public import Landau.PeelDerivative
public import Landau.MarkMaskSmooth

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ}

theorem charge_slice (r : Frame A k) (a : Data A) (hc : MarkCut L ψ)
    (hu : ContDiff ℝ ∞ u) :
    avg r (slowCharge u ψ A) a = fastWeight ψ A (fill r a 0) *
      sqCost (slowField u ψ A ∘ fill r a) := by
  have hd : Differentiable ℝ (slowField u ψ A) := by
    exact (hu.mul (slow_smooth hc A)).differentiable (by simp)
  have hw (y : Gas k) :
      fastWeight ψ A (fill r a y) = fastWeight ψ A (fill r a 0) := by
    unfold fastWeight
    refine Finset.prod_congr rfl ?_
    intro i hi
    simp only [fill, dif_pos hi]
  have hdir (y : Gas k) :
      dirichlet (slowField u ψ A ∘ fill r a) y =
        ∑ i ∈ Aᶜ, ∑ j ∈ Aᶜ, ‖rotation (slowField u ψ A) i j (fill r a y)‖^2 := by
    unfold dirichlet
    simp only [r.fill_rotation a (slowField u ψ A) hd y]
    exact r.reindex_pair (fun i j => ‖rotation (slowField u ψ A) i j (fill r a y)‖^2)
  unfold avg sqCost
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [slowCharge, hw y, hdir y]

end Peel

end Landau
