-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SquareFields

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma radial_differentiable_eval {n : ℕ} (i : Idx n) :
    Differentiable ℝ (fun y : Gas n => y i) :=
  (ContinuousLinearMap.proj i : Gas n →L[ℝ] V).differentiable

private lemma radial_differentiable_cross {n : ℕ} (i j : Idx n) (k : Fin 3) :
    Differentiable ℝ (fun y : Gas n => cross (y i) (y j) k) := by
  have h (r : Idx n) (s : Fin 3) :
      Differentiable ℝ (fun y : Gas n => y r s) :=
    (EuclideanSpace.proj s : V →L[ℝ] ℝ).differentiable.comp
      (radial_differentiable_eval r)
  fin_cases k
  · exact ((h i 1).mul (h j 2)).sub ((h i 2).mul (h j 1))
  · exact ((h i 2).mul (h j 0)).sub ((h i 0).mul (h j 2))
  · exact ((h i 0).mul (h j 1)).sub ((h i 1).mul (h j 0))

theorem radial_product {n : ℕ} {φ : ℝ → ℝ} (hc : ContDiff ℝ 2 φ)
    (i j : Idx n) (k : Fin 3) (x : Gas n) (a : ℝ) :
    let F := fun y : Gas n => deriv φ (‖y i‖^2) - deriv φ (‖y j‖^2)
    let G := fun y : Gas n => cross (y i) (y j) k
    along (pairDirection i j k) (fun y => a * (F y * G y)) x =
      a * (along (pairDirection i j k) F x * G x + F x * along (pairDirection i j k) G x) := by
  intro F G
  have hd : ContDiff ℝ 1 (deriv φ) := by
    have hs : ContDiff ℝ (1 + 1) φ := by
      simpa only [one_add_one_eq_two] using hc
    rw [contDiff_succ_iff_deriv] at hs
    tauto
  have hd' : Differentiable ℝ (deriv φ) := hd.differentiable one_ne_zero
  have hsq (r : Idx n) : Differentiable ℝ (fun y : Gas n => ‖y r‖ ^ 2) :=
    (radial_differentiable_eval r).norm_sq (𝕜 := ℝ)
  have hF : Differentiable ℝ F :=
    (hd'.comp (hsq i)).sub (hd'.comp (hsq j))
  have hG : Differentiable ℝ G := radial_differentiable_cross i j k
  have hp := ((hF x).hasFDerivAt.mul (hG x).hasFDerivAt).const_smul a
  unfold along
  refine (congrArg (fun L : Gas n →L[ℝ] ℝ => L (pairDirection i j k x))
    hp.fderiv).trans ?_
  change a * (F x * fderiv ℝ G x (pairDirection i j k x) +
    G x * fderiv ℝ F x (pairDirection i j k x)) = _
  ring

end Landau
