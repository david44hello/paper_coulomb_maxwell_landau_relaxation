-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpDefs
public import Landau.MarkFlux

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

private lemma sharp_radial_fderiv {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (x y : Gas n) :
    fderiv ℝ (fun z : Gas n => p (‖z 0‖^2)) x y =
      2 * deriv p (‖x 0‖^2) * inner ℝ (x 0) (y 0) := by
  let pr : Gas n →L[ℝ] V := ContinuousLinearMap.proj (0 : Idx n)
  let B : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  have hd : Differentiable ℝ p := hp.differentiable (by simp)
  have hB : HasFDerivAt (B.comp pr) (B.comp pr) x :=
    (B.comp pr).hasFDerivAt
  have hq := hB.clm_apply pr.hasFDerivAt
  have h := (hd ((B.comp pr) x (pr x))).hasDerivAt.hasFDerivAt.comp x hq
  have he : (fun z : Gas n => p (‖z 0‖^2)) =
      p ∘ (fun z : Gas n => (B.comp pr) z (pr z)) := by
    funext z
    change p (‖z 0‖^2) = p (inner ℝ (z 0) (z 0))
    rw [real_inner_self_eq_norm_sq]
  have hsymm : inner ℝ (y 0) (x 0) = inner ℝ (x 0) (y 0) :=
    real_inner_comm _ _
  have hinner (v w : V) : innerSL ℝ v w = inner ℝ v w := rfl
  rw [he, h.fderiv]
  simp [B, pr, hinner, real_inner_self_eq_norm_sq, hsymm] <;> ring

private lemma sharp_inner_basis (v : V) (k : Fin 3) :
    inner ℝ v (EuclideanSpace.single k (1 : ℝ)) = v k := by
  have hs (i : Fin 3) :
      EuclideanSpace.single k (1 : ℝ) i = if i = k then 1 else 0 := by
    change (Pi.single k (1 : ℝ) : Fin 3 → ℝ) i = _
    by_cases hi : i = k
    · subst i
      rw [Pi.single_eq_same, if_pos rfl]
    · rw [Pi.single_eq_of_ne hi, if_neg hi]
  simp [PiLp.inner_apply, Real.inner_apply, hs, ite_mul, mul_ite]

private lemma sharp_radial_grad {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (x : Gas n) (i : Idx n) :
    grad (fun y => p (‖y 0‖^2)) x i =
      if i = 0 then (2 * deriv p (‖x 0‖^2)) • x 0 else 0 := by
  by_cases hi : i = 0
  · subst i
    rw [if_pos rfl]
    ext k
    change fderiv ℝ (fun y : Gas n => p (‖y 0‖^2)) x
      (Pi.single 0 (EuclideanSpace.single k 1)) =
        (2 * deriv p (‖x 0‖^2)) * x 0 k
    rw [sharp_radial_fderiv hp, Pi.single_eq_same, sharp_inner_basis]
  · rw [if_neg hi]
    ext k
    change fderiv ℝ (fun y : Gas n => p (‖y 0‖^2)) x
      (Pi.single i (EuclideanSpace.single k 1)) = 0
    rw [sharp_radial_fderiv hp, Pi.single_eq_of_ne (Ne.symm hi),
      inner_zero_right, mul_zero]

private lemma sharp_cross_radial (v w : V) (a : ℝ) :
    cross (v - w) (a • v) = a • cross v w := by
  ext k
  fin_cases k
  · change (v 1 - w 1) * (a * v 2) - (v 2 - w 2) * (a * v 1) =
      a * (v 1 * w 2 - v 2 * w 1)
    ring
  · change (v 2 - w 2) * (a * v 0) - (v 0 - w 0) * (a * v 2) =
      a * (v 2 * w 0 - v 0 * w 2)
    ring
  · change (v 0 - w 0) * (a * v 1) - (v 1 - w 1) * (a * v 0) =
      a * (v 0 * w 1 - v 1 * w 0)
    ring

theorem radial_rotation {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p)
    (x : Gas n) (j : Idx n) (hj : j ≠ 0) :
    ‖rotation (fun y => p (‖y 0‖^2)) 0 j x‖^2 =
      4 * (deriv p (‖x 0‖^2))^2 * ‖cross (x 0) (x j)‖^2 ∧
    ∀ i : Idx n, i ≠ 0 → rotation (fun y => p (‖y 0‖^2)) i j x = 0 := by
  constructor
  · unfold rotation
    rw [sharp_radial_grad hp x 0, sharp_radial_grad hp x j,
      if_pos rfl, if_neg hj, sub_zero, sharp_cross_radial,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  · intro i hi
    unfold rotation
    rw [sharp_radial_grad hp x i, sharp_radial_grad hp x j,
      if_neg hi, if_neg hj, sub_zero]
    simpa only [zero_smul] using sharp_cross_radial (x i) (x j) 0

end Sharp

end Landau
