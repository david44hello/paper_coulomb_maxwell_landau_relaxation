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

private lemma sphereGrad_add_const (hf : ContDiff ℝ ∞ f) (c : ℝ) (x : Gas n) :
    sphereGrad (fun y => f y + c) x = sphereGrad f x := by
  have hdf : HasFDerivAt f (fderiv ℝ f x) x :=
    (hf.differentiable (by simp) x).hasFDerivAt
  have hc : HasFDerivAt (fun _ : Gas n => c) (0 : Gas n →L[ℝ] ℝ) x := by
    apply hasFDerivAt_const
  have he : (f + (fun _ : Gas n => c)) = (fun y => f y + c) := by
    funext y
    rw [Pi.add_apply]
  have hd : fderiv ℝ (fun y => f y + c) x = fderiv ℝ f x := by
    rw [← he, (hdf.add hc).fderiv, add_zero]
  unfold sphereGrad grad
  rw [hd]

private lemma contraction_sphereGrad_continuous {X : Gas n → Gas n}
    (hX : Continuous X) (hf : ContDiff ℝ ∞ f) :
    Continuous (fun x => contraction X x (sphereGrad f x)) := by
  unfold contraction
  apply continuous_finsetSum
  intro i _
  apply Continuous.inner
  · exact (continuous_apply i).comp hX
  · exact (continuous_apply i).comp (sphereGrad_continuous hf)

private lemma divergenceTerm_integrable {X : Gas n → Gas n} {D : Field n}
    (hX : Continuous X) (hD : Continuous D) (hg : ContDiff ℝ ∞ g) :
    Integrable (divergenceTerm X D g) (πN n) := by
  have hc := contraction_sphereGrad_continuous hX hg
  have htwo : Continuous (fun _ : Gas n => (2 : ℝ)) := continuous_const
  have hcont : Continuous (divergenceTerm X D g) := by
    unfold divergenceTerm
    exact (hD.mul (hg.continuous.pow 2)).add
      ((htwo.mul hg.continuous).mul hc)
  exact memLp_one_iff_integrable.mp (shell_bounded hcont 1)

private lemma divergenceTerm_difference {X : Gas n → Gas n} {D : Field n}
    (hf : ContDiff ℝ ∞ f) (x : Gas n) :
    divergenceTerm X D (fun y => f y + 1) x -
      divergenceTerm X D (fun y => f y + (-1)) x =
      4 * (D x * f x + contraction X x (sphereGrad f x)) := by
  unfold divergenceTerm
  rw [sphereGrad_add_const hf 1 x, sphereGrad_add_const hf (-1) x]
  ring

theorem integrate_linear {X : Gas n → Gas n} {D : Field n}
    (hX : Continuous X) (hD : Continuous D)
    (hi : ∀ g : Field n, ContDiff ℝ ∞ g → (∫ x, divergenceTerm X D g x ∂πN n) = 0)
    (hf : ContDiff ℝ ∞ f) :
    (∫ x, contraction X x (sphereGrad f x) ∂πN n) = -pair D f := by
  have hp : ContDiff ℝ ∞ (fun x => f x + 1) :=
    hf.add contDiff_const
  have hm : ContDiff ℝ ∞ (fun x => f x + (-1)) :=
    hf.add contDiff_const
  have ip := divergenceTerm_integrable hX hD hp
  have im := divergenceTerm_integrable hX hD hm
  have idf : Integrable (fun x => D x * f x) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded (hD.mul hf.continuous) 1)
  have ic : Integrable (fun x => contraction X x (sphereGrad f x)) (πN n) :=
    memLp_one_iff_integrable.mp
      (shell_bounded (contraction_sphereGrad_continuous hX hf) 1)
  have heq : 4 * (pair D f +
      (∫ x, contraction X x (sphereGrad f x) ∂πN n)) = 0 := by
    unfold pair
    rw [← integral_add idf ic, ← integral_const_mul]
    calc
      _ = ∫ x, (divergenceTerm X D (fun y => f y + 1) x -
          divergenceTerm X D (fun y => f y + (-1)) x) ∂πN n := by
            apply integral_congr_ae
            filter_upwards with x
            exact (divergenceTerm_difference (X := X) (D := D) hf x).symm
      _ = 0 := by
            rw [integral_sub ip im, hi _ hp, hi _ hm, sub_self]
  linarith only [heq]

end Harmonics

end Landau
