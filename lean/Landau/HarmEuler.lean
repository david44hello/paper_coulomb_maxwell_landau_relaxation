-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.HarmonicData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Harmonics
open SphereCalculus
variable {n k j : ℕ} {f g h p u : Field n} {x : Gas n} {a : ℝ}

private lemma smooth_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x : E) : DifferentiableAt ℝ f x := by
  first
    | exact (hf.differentiable (by simp)).differentiableAt
    | exact (hf.differentiable (by norm_num)).differentiableAt
    | exact (hf.differentiable (by exact_mod_cast le_top)).differentiableAt

private lemma radial_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (a : ℝ) :
    fderiv ℝ (fun _ : E => a) x x = ((0 : ℕ) : ℝ) * a := by
  have hd : fderiv ℝ (fun _ : E => a) x = 0 := (hasFDerivAt_const a x).fderiv
  simp [hd]

private lemma radial_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (c : ℝ) :
    fderiv ℝ (0 : E → ℝ) x x = c * (0 : E → ℝ) x := by
  have hd : fderiv ℝ (0 : E → ℝ) x = 0 := (hasFDerivAt_const (0 : ℝ) x).fderiv
  simp [hd]

private lemma radial_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} {c : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (ihf : fderiv ℝ f x x = c * f x) (ihg : fderiv ℝ g x x = c * g x) :
    fderiv ℝ (f + g) x x = c * (f + g) x := by
  have hp := hf.hasFDerivAt.add hg.hasFDerivAt
  have hd : fderiv ℝ (f + g) x = fderiv ℝ f x + fderiv ℝ g x := hp.fderiv
  have he : fderiv ℝ (f + g) x x = fderiv ℝ f x x + fderiv ℝ g x x := by
    first
      | exact congrArg (fun A : E →L[ℝ] ℝ => A x) hd
      | simp [hd]
  rw [he, ihf, ihg]
  change c * f x + c * g x = c * (f x + g x)
  ring

private lemma radial_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {c : ℝ} (a : ℝ)
    (hf : DifferentiableAt ℝ f x) (ih : fderiv ℝ f x x = c * f x) :
    fderiv ℝ (a • f) x x = c * (a • f) x := by
  have hp := hf.hasFDerivAt.const_smul a
  have hd : fderiv ℝ (a • f) x = a • fderiv ℝ f x := hp.fderiv
  have he : fderiv ℝ (a • f) x x = a * fderiv ℝ f x x := by
    first
      | exact congrArg (fun A : E →L[ℝ] ℝ => A x) hd
      | simp [hd]
  rw [he, ih]
  change a * (c * f x) = c * (a * f x)
  ring

private lemma radial_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (k : ℕ) (L : E →L[ℝ] ℝ)
    (hf : DifferentiableAt ℝ f x) (ih : fderiv ℝ f x x = (k : ℝ) * f x) :
    fderiv ℝ (fun y => L y * f y) x x = ((k + 1 : ℕ) : ℝ) * (L x * f x) := by
  have hL : HasFDerivAt (fun y => L y) L x := L.hasFDerivAt
  have hp := hL.mul hf.hasFDerivAt
  have hd : fderiv ℝ (fun y => L y * f y) x = L x • fderiv ℝ f x + f x • L :=
    hp.fderiv
  have he : fderiv ℝ (fun y => L y * f y) x x = L x * fderiv ℝ f x x + f x * L x := by
    first
      | exact congrArg (fun A : E →L[ℝ] ℝ => A x) hd
      | simp [hd]
  rw [he, ih]
  push_cast
  ring

theorem euler (hs : ∀ {l} {p : Field n}, Hom n l p → ContDiff ℝ ∞ p)
    (hf : Hom n k f) (x : Gas n) : fderiv ℝ f x x = (k:ℝ) * f x := by
  induction hf with
  | constant a => exact radial_const x a
  | zero k => exact radial_zero x (k : ℝ)
  | add hf hg ihf ihg =>
    exact radial_add (smooth_point (hs hf) x) (smooth_point (hs hg) x) ihf ihg
  | scale a hf ih => exact radial_scale a (smooth_point (hs hf) x) ih
  | step L hf ih => exact radial_step _ L (smooth_point (hs hf) x) ih

end Harmonics

end Landau
