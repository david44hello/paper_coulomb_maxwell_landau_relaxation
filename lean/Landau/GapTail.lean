-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Frame
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem small_l2 {n : ℕ} (f : Field n) (hf : Continuous f)
    (hpos : ∀ x, 0 < f x) (hn : (∫ x, f x ^ 2 ∂πN n) = 1) :
    (∫ x, (f x - 1)^2 ∂πN n) ≤ 2 * variance (πN n) f := by
  letI := gas_probability n
  have hi : Integrable f (πN n) :=
    (shell_bounded hf 1).integrable le_rfl
  have hsq : Continuous (fun x => f x ^ 2) :=
    hf.pow 2
  have hi₂ : Integrable (fun x => f x ^ 2) (πN n) :=
    (shell_bounded hsq 1).integrable le_rfl
  have hexp (a : ℝ) :
      (∫ x, (f x - a) ^ 2 ∂πN n) =
        1 - 2 * a * (∫ x, f x ∂πN n) + a ^ 2 := by
    have hlin : Integrable (fun x => 2 * a * f x) (πN n) :=
      hi.const_mul (2 * a)
    have hsub : Integrable (fun x => f x ^ 2 - 2 * a * f x) (πN n) :=
      hi₂.sub hlin
    have hpoint (x : Gas n) :
        (f x - a) ^ 2 = f x ^ 2 - 2 * a * f x + a ^ 2 := by
      ring
    simp_rw [hpoint]
    rw [integral_add hsub (integrable_const (a ^ 2)),
      integral_sub hi₂ hlin, hn, integral_const_mul, integral_const]
    simp
  have hzero : 0 ≤ (∫ x, (f x - 1) ^ 2 ∂πN n) :=
    integral_nonneg fun x => sq_nonneg _
  rw [hexp 1] at hzero
  have hle : (∫ x, f x ∂πN n) ≤ 1 := by
    linarith
  have hge : 0 ≤ (∫ x, f x ∂πN n) :=
    integral_nonneg fun x => (hpos x).le
  unfold variance
  rw [hexp 1, hexp (∫ x, f x ∂πN n)]
  nlinarith [mul_nonneg hge (sub_nonneg.mpr hle)]

theorem reduced_translate {n : ℕ} (f : Field n) (c : ℝ) :
    reduced (fun x => f x - c) = reduced f := by
  have hd (x : Gas n) :
      fderiv ℝ (fun y => f y - c) x = fderiv ℝ f x := by
    simp [fderiv_sub_const]
  have hg (x : Gas n) :
      grad (fun y => f y - c) x = grad f x := by
    funext i
    unfold Landau.grad
    rw [hd x]
  simp only [reduced, sphereGrad, hg]

end Landau
