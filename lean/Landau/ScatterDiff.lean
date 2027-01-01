-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.EigenInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma scatter_line {n : ℕ} (x z : Gas n) (a b : V) :
    (fun t : ℝ => scatter (x + t • z) a b) =
      (fun t : ℝ => scatter x a b + t * mixed x z a b +
        t * t * scatter z a b) := by
  funext t
  unfold scatter mixed
  simp only [Pi.add_apply, Pi.smul_apply, inner_add_right, inner_smul_right,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

private lemma scatter_fun_add {E : Type} [Add E] (f g : ℝ → E) :
    f + g = (fun t => f t + g t) := by
  funext t
  simp only [Pi.add_apply]

private lemma scatter_line_deriv {n : ℕ} (x z : Gas n) (a b : V) :
    HasDerivAt (fun t : ℝ => scatter (x + t • z) a b) (mixed x z a b) 0 := by
  rw [scatter_line]
  have ht := hasDerivAt_id' (0 : ℝ)
  have h :=
    ((hasDerivAt_const (0 : ℝ) (scatter x a b)).add
      (ht.mul_const (mixed x z a b))).add
        ((ht.mul ht).mul_const (scatter z a b))
  simp only [scatter_fun_add, zero_mul, mul_zero, one_mul, mul_one,
    zero_add, add_zero] at h
  exact h

theorem scatter_diff {n : ℕ} (x z : Gas n) (a b : V) :
    fderiv ℝ (fun y => scatter y a b) x z = mixed x z a b := by
  have hd : Differentiable ℝ (fun y : Gas n => scatter y a b) := by
    have h (A B : V →L[ℝ] ℝ) :
        Differentiable ℝ (fun y : Gas n => ∑ i, A (y i) * B (y i)) := by
      fun_prop
    simpa [scatter] using h (innerSL ℝ a) (innerSL ℝ b)
  have hline : HasDerivAt (fun t : ℝ => x + t • z) z 0 := by
    have h := (hasDerivAt_const (0 : ℝ) x).add
      ((hasDerivAt_id' (0 : ℝ)).smul_const z)
    simp only [scatter_fun_add, one_smul, zero_add] at h
    exact h
  have hcomp : HasDerivAt (fun t : ℝ => scatter (x + t • z) a b)
      (fderiv ℝ (fun y => scatter y a b) x z) 0 := by
    simpa only [Function.comp_def, zero_smul, add_zero] using
      (hd (x + (0 : ℝ) • z)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  exact hcomp.unique (scatter_line_deriv x z a b)

end Landau
