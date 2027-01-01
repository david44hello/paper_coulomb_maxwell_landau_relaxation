-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs
public import Landau.GaussPair

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

private lemma cluster_norm_sq (x : V) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [Real.inner_apply, dotProduct]

open Matrix in
private lemma cluster_cross_sq (v w : V) :
    ‖cross v w‖ ^ 2 =
      ‖v‖ ^ 2 * ‖w‖ ^ 2 - (v.ofLp ⬝ᵥ w.ofLp) ^ 2 := by
  simp only [cluster_norm_sq]
  change (v.ofLp ⨯₃ w.ofLp) ⬝ᵥ (v.ofLp ⨯₃ w.ofLp) = _
  rw [cross_dot_cross]
  simp only [dotProduct, Fin.sum_univ_three]
  ring

private lemma cluster_sub_norm_sq (v w : V) :
    ‖v-w‖ ^ 2 =
      ‖v‖ ^ 2 - 2 * (v.ofLp ⬝ᵥ w.ofLp) + ‖w‖ ^ 2 := by
  simp only [cluster_norm_sq]
  change (v.ofLp - w.ofLp) ⬝ᵥ (v.ofLp - w.ofLp) = _
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]
  ring

theorem pair_cross_bounds (v w : V) :
    ‖cross v w‖ ^ 2 = ‖v‖^2 * ‖v-w‖^2 - ((‖v‖^2-‖w‖^2 + ‖v-w‖^2)/2)^2 ∧
    ‖cross v w‖ ^ 2 ≤ ‖v-w‖^2 * ‖w‖^2 := by
  rw [cluster_cross_sq, cluster_sub_norm_sq]
  constructor
  · ring
  · nlinarith only [sq_nonneg ((v.ofLp ⬝ᵥ w.ofLp) - ‖w‖ ^ 2)]

end Cluster

end Landau
