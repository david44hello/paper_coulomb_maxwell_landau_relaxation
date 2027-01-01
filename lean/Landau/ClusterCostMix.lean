-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs
public import Landau.TurnDerivative
public import Landau.PermutationGraph

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

private lemma mix_scalar_bound {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    {c r d : ℝ} (hc : 0 ≤ c)
    (hr : c * (∑ e, (a e)^2) < r^2)
    (hd : r * d = c * ∑ e, a e * b e) :
    d^2 ≤ c * ∑ e, (b e)^2 := by
  have hr0 : 0 < r^2 :=
    lt_of_le_of_lt
      (mul_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hr
  have hb : 0 ≤ c * ∑ e, (b e)^2 :=
    mul_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_left _ hr0
  calc
    r^2 * d^2 = c^2 * (∑ e, a e * b e)^2 := by
      rw [← mul_pow, hd, mul_pow]
    _ ≤ c^2 * ((∑ e, (a e)^2) * ∑ e, (b e)^2) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b) (sq_nonneg c)
    _ = (c * ∑ e, (a e)^2) * (c * ∑ e, (b e)^2) := by ring
    _ ≤ r^2 * (c * ∑ e, (b e)^2) :=
      mul_le_mul_of_nonneg_right hr.le hb

private lemma mix_square_speed {f : ℝ → ℝ} {d : ℝ}
    (hf : HasDerivAt f d 0) :
    HasDerivAt (fun t => (f t)^2) (2 * (f 0 * d)) 0 := by
  simp only [sq]
  rw [show 2 * (f 0 * d) = d * f 0 + f 0 * d by ring]
  exact hf.mul hf

private lemma mix_sum_speed {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (d : ι → ℝ)
    (hf : ∀ e, HasDerivAt (f e) (d e) 0) :
    HasDerivAt (fun t => ∑ e ∈ s, (f e t)^2)
      (2 * ∑ e ∈ s, f e 0 * d e) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty, mul_zero]
      exact hasDerivAt_const _ _
  | @insert e s he ih =>
      simp only [Finset.sum_insert he, mul_add]
      exact (mix_square_speed (hf e)).add ih

private lemma mix_turn_speed (x : Gas n) (i j : Idx n) (k : Fin 3)
    (f : Field n) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (turn i j k t x))
      (rotation f i j x k) 0 := by
  have hf' : HasFDerivAt f (fderiv ℝ f x) (turn i j k 0 x) := by
    rw [turn_zero]
    exact hf.hasFDerivAt
  rw [← rotation_speed]
  exact hf'.comp_hasDerivAt 0 (turn_speed i j k x)

private lemma mix_coordinate_bound {ι : Type*} [Fintype ι]
    (f : ι → Field n) (g : Field n)
    (hf : ∀ e, Differentiable ℝ (f e))
    {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (heq : ∀ y, (g y)^2 = b + c * ∑ e, (f e y)^2)
    (x : Gas n) (i j : Idx n) (k : Fin 3) :
    (rotation g i j x k)^2 ≤ c * ∑ e, (rotation (f e) i j x k)^2 := by
  by_cases hg : DifferentiableAt ℝ g x
  · have hleft := mix_square_speed (mix_turn_speed x i j k g hg)
    simp only [heq, turn_zero] at hleft
    have hsum := mix_sum_speed Finset.univ
      (fun e t => f e (turn i j k t x))
      (fun e => rotation (f e) i j x k)
      (fun e => mix_turn_speed x i j k (f e) (hf e x))
    have hright :
        HasDerivAt
          (fun t : ℝ => b + c * ∑ e, (f e (turn i j k t x))^2)
          (c * (2 * ∑ e, f e x * rotation (f e) i j x k)) 0 := by
      have hadd (v w : ℝ → ℝ) : v + w = fun t => v t + w t := rfl
      have hmul (v w : ℝ → ℝ) : v * w = fun t => v t * w t := rfl
      have h := (hasDerivAt_const (0 : ℝ) b).add
        ((hasDerivAt_const (0 : ℝ) c).mul hsum)
      simp only [hadd, hmul, turn_zero, zero_mul, zero_add] at h
      exact h
    have hder := hleft.unique hright
    refine mix_scalar_bound (fun e => f e x)
      (fun e => rotation (f e) i j x k) (r := g x) hc ?_ ?_
    · rw [heq]
      exact lt_add_of_pos_left _ hb
    · rw [mul_left_comm c 2] at hder
      exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hder
  · rw [← rotation_speed, fderiv_zero_of_not_differentiableAt hg]
    change (0 : ℝ)^2 ≤ c * ∑ e, (rotation (f e) i j x k)^2
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact mul_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem rotation_average_point (hu : ContDiff ℝ ∞ u) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (x : Gas n) (i j : Idx n) :
    ‖rotation (fun y => √(mix u p y)) i j x‖^2 ≤
      (p / Fintype.card (Equiv.Perm (Idx n))) *
      ∑ e : Equiv.Perm (Idx n), ‖rotation (fun y => u (y ∘ e)) i j x‖^2 := by
  let f : Equiv.Perm (Idx n) → Field n := fun e y => u (y ∘ e)
  let g : Field n := fun y => √(mix u p y)
  let c : ℝ := p / Fintype.card (Equiv.Perm (Idx n))
  have hc : 0 ≤ c := div_nonneg hp.le (Nat.cast_nonneg _)
  have hf (e : Equiv.Perm (Idx n)) : Differentiable ℝ (f e) := by
    have hpull : Differentiable ℝ (fun y : Gas n => y ∘ e) := by
      change Differentiable ℝ (fun y : Gas n => fun l : Idx n => y (e l))
      fun_prop
    exact (hu.differentiable (by simp)).comp hpull
  have heq (y : Gas n) : (g y)^2 = (1-p) + c * ∑ e, (f e y)^2 := by
    have hmix : mix u p y = (1-p) + c * ∑ e, (f e y)^2 := by
      simp only [mix, average, c, f, div_eq_mul_inv]
      ring
    change (√(mix u p y))^2 = _
    rw [hmix]
    exact Real.sq_sqrt
      (add_nonneg (sub_nonneg.mpr hp'.le)
        (mul_nonneg hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have hcoord (k : Fin 3) :
      (rotation g i j x k)^2 ≤ c * ∑ e, (rotation (f e) i j x k)^2 :=
    mix_coordinate_bound f g hf (sub_pos.mpr hp') hc heq x i j k
  change ‖rotation g i j x‖^2 ≤ c * ∑ e, ‖rotation (f e) i j x‖^2
  calc
    ‖rotation g i j x‖^2 = ∑ k : Fin 3, (rotation g i j x k)^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
    _ ≤ ∑ k : Fin 3, c * ∑ e, (rotation (f e) i j x k)^2 :=
      Finset.sum_le_sum fun k _ => hcoord k
    _ = c * ∑ e, ‖rotation (f e) i j x‖^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [EuclideanSpace.real_norm_sq_eq]

end Cluster

end Landau
