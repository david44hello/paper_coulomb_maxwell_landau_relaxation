-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut
public import Landau.RadialDirection
public import Landau.PairSmooth
public import Landau.CoeffSmooth
public import Landau.CoeffStay
public import Landau.Diameter

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

private lemma along_product (Y : Gas n → Gas n) {f g : Field n} {x : Gas n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    along Y (fun y => f y * g y) x =
      f x * along Y g x + g x * along Y f x := by
  change fderiv ℝ (f * g) x (Y x) =
    f x * fderiv ℝ g x (Y x) + g x * fderiv ℝ f x (Y x)
  rw [fderiv_mul hf hg] <;> simp [smul_eq_mul]

theorem local_by_parts {u : Field n} (hu : ContDiff ℝ ∞ u)
    (hφ : ContDiff ℝ 2 φ) (γ : ℝ) (he : 0 < ε) (i j : Idx n) (a : Fin 3) (x : Gas n) :
    let Y := pairDirection i j a
    let w := softCoeff γ ε i j
    let z := along Y (radial φ)
    Count n * along Y (fun y => u y ^ 2 * w y * z y) x =
      u x ^ 2 * w x * (Count n * along Y z x) +
      2 * w x * u x * rotation u i j x a * pairTest φ (x i) (x j) a := by
  intro Y w z
  have hu' : DifferentiableAt ℝ u x :=
    hu.differentiable (by simp) x
  have hw : DifferentiableAt ℝ w x :=
    (coeff_smooth γ he i j).1.differentiable (by simp) x
  have hY : DifferentiableAt ℝ Y x :=
    (direction_smooth i j a).differentiable (by simp) x
  have hD : ContDiff ℝ 1 (fderiv ℝ (radial (n := n) φ)) :=
    (radial_smooth (n := n) hφ).fderiv_right (by norm_num)
  have hz : DifferentiableAt ℝ z x :=
    (hD.differentiable (by simp) x).clm_apply hY
  have hsq : DifferentiableAt ℝ (fun y => u y * u y) x :=
    hu'.mul hu'
  have hprod : DifferentiableAt ℝ (fun y => u y * u y * w y) x :=
    hsq.mul hw
  have hw0 : along Y w x = 0 :=
    coeff_stay γ he i j a x
  have hrot : along Y u x = rotation u i j x a :=
    rotation_speed i j a x u
  have hzval : Count n * z x = pairTest φ (x i) (x j) a := by
    change Count n * along (pairDirection i j a) (radial φ) x =
      (2 * (deriv φ (‖x i‖ ^ 2) - deriv φ (‖x j‖ ^ 2))) * cross (x i) (x j) a
    rw [radial_first hφ]
    have hn : Count n ≠ 0 := (count_pos n).ne'
    field_simp [hn] <;> ring
  simp only [pow_two]
  rw [along_product Y hprod hz, along_product Y hsq hw,
    along_product Y hu' hu', hw0, hrot, ← hzval]
  ring

end Soft

end Landau
