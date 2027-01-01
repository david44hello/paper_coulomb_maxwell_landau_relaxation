-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PreEnergy

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

private lemma grad_of_fderiv_scale (f g : Field n) (a : ℝ)
    (h : ∀ x, fderiv ℝ g x = a • fderiv ℝ f x) (x : Gas n) :
    grad g x = a • grad f x := by
  funext i
  ext k
  change fderiv ℝ g x (Pi.single i (EuclideanSpace.single k 1)) =
    a • fderiv ℝ f x (Pi.single i (EuclideanSpace.single k 1))
  rw [h x] <;> rfl

private lemma rotation_of_fderiv_scale (f g : Field n) (a : ℝ)
    (h : ∀ x, fderiv ℝ g x = a • fderiv ℝ f x)
    (i j : Idx n) (x : Gas n) :
    rotation g i j x = a • rotation f i j x := by
  ext k
  change rotation g i j x k = a • (rotation f i j x k)
  simp only [← rotation_speed, h] <;> rfl

private lemma tangentPart_scale (x w : Gas n) (a : ℝ) :
    tangentPart x (a • w) = a • tangentPart x w := by
  funext i
  simp only [tangentPart, center, Pi.smul_apply, inner_smul_right,
    ← Finset.smul_sum, ← Finset.mul_sum, mul_div_assoc, smul_sub, smul_smul]
  rw [mul_comm (Count n)⁻¹ a]

private lemma sphereGrad_of_fderiv_scale (f g : Field n) (a : ℝ)
    (h : ∀ x, fderiv ℝ g x = a • fderiv ℝ f x) (x : Gas n) :
    sphereGrad g x = a • sphereGrad f x := by
  unfold sphereGrad
  rw [grad_of_fderiv_scale f g a h x, tangentPart_scale]

private lemma energy_scale (v : Gas n) (a : ℝ) :
    energy (a • v) = a ^ 2 * energy v := by
  simp only [energy, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, Finset.mul_sum]

private lemma scale_lintegral (a : ℝ) {u v : Gas n → ℝ≥0∞}
    (h : ∀ x, u x = ENNReal.ofReal (a ^ 2) * v x) :
    (∫⁻ x, u x ∂πN n) =
      ENNReal.ofReal (a ^ 2) * ∫⁻ x, v x ∂πN n := by
  have hu : u = fun x => ENNReal.ofReal (a ^ 2) * v x := funext h
  rw [hu]
  apply lintegral_const_mul'
  exact ENNReal.ofReal_ne_top

private lemma regularCost_of_scale (γ ε : ℝ) (G H : Flux n) (a : ℝ)
    (h : ∀ i j x, H i j x = a • G i j x) :
    regularCost γ ε H = ENNReal.ofReal (a ^ 2) * regularCost γ ε G := by
  unfold regularCost
  rw [mul_left_comm (ENNReal.ofReal (a ^ 2))]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  apply scale_lintegral a
  intro x
  rw [h i j x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    ENNReal.ofReal_mul (sq_nonneg a), mul_left_comm]

private lemma core_of_fderiv_scale (γ ε δ : ℝ) (f g : Field n) (a : ℝ)
    (h : ∀ x, fderiv ℝ g x = a • fderiv ℝ f x) :
    ellipticCore γ ε δ g = ENNReal.ofReal (a ^ 2) * ellipticCore γ ε δ f := by
  have hc : regularCost γ ε (rotation g) =
      ENNReal.ofReal (a ^ 2) * regularCost γ ε (rotation f) :=
    regularCost_of_scale γ ε (rotation f) (rotation g) a
      (rotation_of_fderiv_scale f g a h)
  have hs : (∫⁻ x, ENNReal.ofReal (energy (sphereGrad g x)) ∂πN n) =
      ENNReal.ofReal (a ^ 2) *
        ∫⁻ x, ENNReal.ofReal (energy (sphereGrad f x)) ∂πN n := by
    apply scale_lintegral a
    intro x
    rw [sphereGrad_of_fderiv_scale f g a h x, energy_scale,
      ENNReal.ofReal_mul (sq_nonneg a)]
  unfold ellipticCore
  rw [hc, hs, mul_add,
    mul_left_comm (ENNReal.ofReal (Count n / 4)) (ENNReal.ofReal (a ^ 2)),
    mul_left_comm (ENNReal.ofReal δ) (ENNReal.ofReal (a ^ 2))]

theorem core_scale (γ ε δ : ℝ) (f : Field n)
    (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ellipticCore γ ε δ (a • f) = ENNReal.ofReal (a^2) * ellipticCore γ ε δ f := by
  apply core_of_fderiv_scale γ ε δ f (a • f) a
  intro x
  exact fderiv_const_smul (hf.differentiable (by simp) x) a

theorem core_unit (n : ℕ) (γ ε δ : ℝ) :
    ellipticCore (n := n) γ ε δ (fun _ => 1) = 0 := by
  have h := core_of_fderiv_scale γ ε δ
    (fun _ : Gas n => 1) (fun _ => 1) 0 (by
      intro x
      simp [fderiv_const])
  simpa using h

end ClosureForm

end Landau
