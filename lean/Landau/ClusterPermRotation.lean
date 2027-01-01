-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs
public import Landau.PermutationGraph
public import Landau.PermutationCost

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

private def pg_reindex (e : Equiv.Perm (Idx n)) : Gas n →L[ℝ] Gas n where
  toFun x := x ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    apply continuous_pi
    intro i
    exact continuous_apply (e i)

private theorem pg_single (e : Equiv.Perm (Idx n)) (i : Idx n) (s : V) :
    pg_reindex e (Pi.single i s) = Pi.single (e.symm i) s := by
  funext j
  change (Pi.single i s : Gas n) (e j) = (Pi.single (e.symm i) s : Gas n) j
  by_cases h : j = e.symm i
  · subst j
    simp
  · have he : e j ≠ i := by
      intro hij
      apply h
      rw [← hij, e.symm_apply_apply]
    rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne h]

private theorem pg_grad (e : Equiv.Perm (Idx n)) (hu : Differentiable ℝ u)
    (x : Gas n) (i : Idx n) :
    grad (fun y : Gas n => u (y ∘ e)) x i = grad u (x ∘ e) (e.symm i) := by
  have hd : HasFDerivAt (fun y : Gas n => u (y ∘ e))
      ((fderiv ℝ u (x ∘ e)).comp (pg_reindex e)) x :=
    (hu (pg_reindex e x)).hasFDerivAt.comp x (pg_reindex e).hasFDerivAt
  unfold grad
  rw [hd.fderiv]
  apply congrArg (WithLp.toLp 2)
  funext k
  rw [ContinuousLinearMap.comp_apply, pg_single]

private theorem pg_rotation (e : Equiv.Perm (Idx n)) (hu : Differentiable ℝ u)
    (i j : Idx n) (x : Gas n) :
    rotation (fun y : Gas n => u (y ∘ e)) i j x =
      rotation u (e.symm i) (e.symm j) (x ∘ e) := by
  simp only [rotation, pg_grad e hu, Function.comp_apply, Equiv.apply_symm_apply]

theorem permuted_cost (e : Equiv.Perm (Idx n)) (hu : ContDiff ℝ ∞ u) (γ : ℝ) :
    cost γ (rotation (fun y => u (y ∘ e))) = cost γ (rotation u) := by
  have hd : Differentiable ℝ u := hu.differentiable (by simp)
  have hr : rotation (fun y : Gas n => u (y ∘ e)) =
      fun i j x => rotation u (e.symm i) (e.symm j) (x ∘ e) := by
    funext i j x
    exact pg_rotation e hd i j x
  rw [hr]
  exact permute_cost e γ (rotation u)

end Cluster

end Landau
