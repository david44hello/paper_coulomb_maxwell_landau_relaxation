-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

private lemma norm_sq_derivative (v : V) :
    ∃ D : V →L[ℝ] ℝ, HasFDerivAt (fun x : V => ‖x‖ ^ 2) D v ∧
      ∀ j : Fin 3, D (EuclideanSpace.single j 1) = 2 * v j := by
  have hi : HasFDerivAt (fun x : V => x) (ContinuousLinearMap.id ℝ V) v :=
    hasFDerivAt_id (𝕜 := ℝ) v
  refine ⟨_, hi.norm_sq, ?_⟩
  intro j
  simp [two_smul, two_mul, EuclideanSpace.inner_single_right]

private lemma gas_exp_eq (s : ℝ) :
    gas s = fun x : V =>
      ((s ^ 3)⁻¹ * (2 * π) ^ (-(3 / 2 : ℝ))) *
        exp ((-((s ^ 2)⁻¹) / 2) * ‖x‖ ^ 2) := by
  funext x
  have hn : ‖s⁻¹ • x‖ ^ 2 = (s ^ 2)⁻¹ * ‖x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  have he : -(‖s⁻¹ • x‖ ^ 2 / 2) =
      (-((s ^ 2)⁻¹) / 2) * ‖x‖ ^ 2 := by
    rw [hn]
    ring
  unfold gas maxwellian
  rw [he, ← mul_assoc]

private lemma gas_derivative (s : ℝ) (v : V) :
    ∃ D : V →L[ℝ] ℝ, HasFDerivAt (gas s) D v ∧
      ∀ j : Fin 3, D (EuclideanSpace.single j 1) =
        -((s ^ 2)⁻¹) * gas s v * v j := by
  obtain ⟨A, hA, hAj⟩ := norm_sq_derivative v
  rw [gas_exp_eq s]
  have hd := (hA.const_mul (-((s ^ 2)⁻¹) / 2)).exp
  refine ⟨_, hd.const_mul ((s ^ 3)⁻¹ * (2 * π) ^ (-(3 / 2 : ℝ))), ?_⟩
  intro j
  simp [hAj] <;> ring

private lemma sample_derivative (R : ℝ) (v : V) :
    ∃ D : V →L[ℝ] ℝ, HasFDerivAt (sample R) D v ∧
      ∀ j : Fin 3, D (EuclideanSpace.single j 1) =
        2 * (-2 * cool R v - (2 * R ^ 2)⁻¹ * warm R v) * v j := by
  obtain ⟨A, hA, hAj⟩ := gas_derivative (1 / 2) v
  obtain ⟨B, hB, hBj⟩ := gas_derivative R v
  have hd := (hA.const_mul (1 - fraction R)).add (hB.const_mul (fraction R))
  refine ⟨_, hd, ?_⟩
  intro j
  change (1 - fraction R) * A (EuclideanSpace.single j 1) +
    fraction R * B (EuclideanSpace.single j 1) = _
  simp only [hAj, hBj, cool, warm, mul_inv_rev]
  ring

private lemma sqrt_derivative_algebra {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    1 / (2 * √a) * (2 * b * c) = (b / a * √a) * c := by
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  calc
    _ = (b / (√a) ^ 2 * √a) * c := by
      field_simp <;> ring
    _ = _ := by rw [Real.sq_sqrt ha.le]

theorem sample_gradient (hr : 2 ≤ R) (v : V) (hv : 0 < sample R v)
    (j : Fin 3) :
    fderiv ℝ (fun x => √(sample R x)) v (EuclideanSpace.single j 1) = slope R v j := by
  obtain ⟨D, hD, hDj⟩ := sample_derivative R v
  rw [(hD.sqrt hv.ne').fderiv]
  change _ = (coefficient R v * √(sample R v)) * v j
  have hsmul (a : ℝ) :
      (a • D) (EuclideanSpace.single j 1) =
        a * D (EuclideanSpace.single j 1) := rfl
  rw [hsmul, hDj j, coefficient, ← sqrt_derivative_algebra hv] <;> ring

end Bath

end Landau
