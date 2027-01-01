-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SmoothApprox
public import Landau.TangentDual

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace TraceL2
variable {n : ℕ}

private lemma trace_basis (w : V) :
    w = ∑ k : Fin 3, w k • EuclideanSpace.single k (1 : ℝ) := by
  ext a
  let ev : V →+ ℝ :=
    { toFun := fun u => u a
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change w a = ev (∑ k : Fin 3, w k • EuclideanSpace.single k (1 : ℝ))
  rw [map_sum]
  change w a = ∑ k : Fin 3, w k * (Pi.single k (1 : ℝ) : Fin 3 → ℝ) a
  simp [Pi.single_apply, mul_ite]

private lemma trace_slot (L : Gas n →L[ℝ] ℝ) (i : Idx n) (w : V) :
    L (Pi.single i w) =
      ∑ k : Fin 3, w k * L (Pi.single i (EuclideanSpace.single k (1 : ℝ))) := by
  have hw : (Pi.single i w : Gas n) =
      ∑ k : Fin 3, w k •
        (Pi.single i (EuclideanSpace.single k (1 : ℝ)) : Gas n) := by
    funext j
    rw [Finset.sum_apply]
    by_cases h : j = i
    · subst j
      simp only [Pi.smul_apply, Pi.single_eq_same]
      exact trace_basis w
    · simp [Pi.smul_apply, Pi.single_apply, h, Ne.symm h]
  rw [hw, map_sum]
  simp only [map_smul, smul_eq_mul]

private lemma trace_grad (f : Field n) (x w : Gas n) :
    fderiv ℝ f x w = ∑ i, inner ℝ (grad f x i) (w i) := by
  have hw : (∑ i, (Pi.single i (w i) : Gas n)) = w := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    fderiv ℝ f x w =
        ∑ i, fderiv ℝ f x (Pi.single i (w i)) := by
      rw [← map_sum, hw]
    _ = ∑ i, inner ℝ (grad f x i) (w i) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [trace_slot, PiLp.inner_apply]
      refine Finset.sum_congr rfl ?_
      intro k _
      rfl

private lemma trace_chain {v : Field n} (hv : ContDiff ℝ ∞ v)
    (z : Parameters) (c : ℝ) (x w : Gas n) :
    fderiv ℝ (fun y => c * v (affineTest z y)) x w =
      c * fderiv ℝ v (affineTest z x) (√z.2 • w) := by
  let A : Gas n →L[ℝ] Gas n := √z.2 • ContinuousLinearMap.id ℝ (Gas n)
  let B : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
  have hA : HasFDerivAt (affineTest (n := n) z) A x := by
    exact A.hasFDerivAt.const_add (fun _ : Idx n => z.1)
  have hd : DifferentiableAt ℝ v (affineTest z x) :=
    hv.differentiable (by simp) (affineTest z x)
  have hchain : HasFDerivAt (fun y : Gas n => c * v (affineTest z y))
      (B.comp ((fderiv ℝ v (affineTest z x)).comp A)) x :=
    B.hasFDerivAt.comp x (hd.hasFDerivAt.comp x hA)
  exact DFunLike.congr_fun hchain.fderiv w

theorem differential {v : Field n} (hv : ContDiff ℝ ∞ v) (z : Parameters) (c : ℝ)
    (Y : Directions n) (i j : Idx n) (x : Gas n) :
    tripleD Y (fun x => c * v (affineTest z x)) i j x =
      traceVector c (√z.2) (Y i j) x (jetAt v (affineTest z x)) := by
  unfold tripleD traceVector
  refine congrArg (WithLp.toLp 2) ?_
  funext k
  unfold along
  rw [trace_chain hv z c x]
  exact congrArg (fun a : ℝ => c * a)
    (trace_grad v (affineTest z x) (√z.2 • Y i j k x))

end TraceL2

end Landau
