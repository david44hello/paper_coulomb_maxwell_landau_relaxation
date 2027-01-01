-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RadialSmooth

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma radial_line {n : ℕ} {φ : ℝ → ℝ} (hc : Differentiable ℝ φ)
    (x y : Gas n) (i : Idx n) :
    HasDerivAt (fun t : ℝ => φ (‖(x + t • y) i‖ ^ 2))
      (deriv φ (‖x i‖ ^ 2) * (2 * inner ℝ (x i) (y i))) 0 := by
  have ht : HasDerivAt (fun t : ℝ => x i + t • y i) (y i) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const (y i)).const_add (x i))
  have h := (hc (‖x i + (0:ℝ) • y i‖ ^ 2)).hasDerivAt.comp (0:ℝ) ht.norm_sq
  simpa only [Function.comp_def,zero_smul,add_zero,Pi.add_apply,Pi.smul_apply] using! h

private lemma radial_fderiv_apply {n : ℕ} {φ : ℝ → ℝ}
    (hc : ContDiff ℝ 2 φ) (x y : Gas n) :
    fderiv ℝ (radial φ) x y =
      (∑ a, deriv φ (‖x a‖ ^ 2) * (2 * inner ℝ (x a) (y a))) / Count n := by
  have ht : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x)
  have hd : Differentiable ℝ (radial (n := n) φ) := (radial_smooth hc).differentiable (by simp)
  have h := (hd (x + (0:ℝ) • y)).hasFDerivAt.comp_hasDerivAt (0:ℝ) ht
  have h' : HasDerivAt (fun t : ℝ => radial φ (x + t • y)) (fderiv ℝ (radial φ) x y) 0 := by
    simpa only [Function.comp_def,zero_smul,add_zero] using h
  apply h'.unique
  exact (HasDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => radial_line (hc.differentiable (by simp)) x y i)).div_const (Count n)

private lemma radial_fderiv_single {n : ℕ} {φ : ℝ → ℝ}
    (hc : ContDiff ℝ 2 φ) (x : Gas n) (a : Idx n) (v : V) :
    fderiv ℝ (radial φ) x (Pi.single a v) =
      deriv φ (‖x a‖ ^ 2) * (2 * inner ℝ (x a) v) / Count n := by
  rw [radial_fderiv_apply hc, Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [Pi.single_eq_of_ne hba]
  · simp

private lemma radial_inner_coords (v w : V) :
    inner ℝ v w = w 0 * v 0 + w 1 * v 1 + w 2 * v 2 := by
  have hr (a b : ℝ) : inner ℝ a b = b * a := by
    first | rfl | exact mul_comm a b
  change (∑ a : Fin 3, inner ℝ (v a) (w a)) = _
  simp only [Fin.sum_univ_three, hr]

private lemma radial_cross_pairing (k : Fin 3) (v w : V) :
    inner ℝ v (cross (axis k) (v - w)) = cross v w k ∧
    inner ℝ w (cross (axis k) (v - w)) = cross v w k := by
  have haxis (a b : Fin 3) :
      axis a b = (Pi.single a (1 : ℝ) : Fin 3 → ℝ) b := by
    rfl
  have hzero (u z : V) :
      cross u z 0 = u 1 * z 2 - u 2 * z 1 := by
    rfl
  have hone (u z : V) :
      cross u z 1 = u 2 * z 0 - u 0 * z 2 := by
    rfl
  have htwo (u z : V) :
      cross u z 2 = u 0 * z 1 - u 1 * z 0 := by
    rfl
  have hsub (a : Fin 3) : (v - w) a = v a - w a := by
    rfl
  constructor <;> fin_cases k <;>
    simp [radial_inner_coords, hzero, hone, htwo, haxis, hsub,
      Pi.single_apply] <;> ring

theorem radial_first {n : ℕ} {φ : ℝ → ℝ} (hc : ContDiff ℝ 2 φ)
    (i j : Idx n) (k : Fin 3) (x : Gas n) :
    along (pairDirection i j k) (radial φ) x =
      2 / Count n * ((deriv φ (‖x i‖^2) - deriv φ (‖x j‖^2)) * (cross (x i) (x j)) k) := by
  unfold along pairDirection pushPair
  rw [map_sub, radial_fderiv_single hc, radial_fderiv_single hc]
  obtain ⟨hi, hj⟩ := radial_cross_pairing k (x i) (x j)
  rw [hi, hj]
  ring

theorem radial_difference {n : ℕ} {φ : ℝ → ℝ} (hc : ContDiff ℝ 2 φ)
    (i j : Idx n) (k : Fin 3) (x : Gas n) :
    along (pairDirection i j k)
      (fun y => deriv φ (‖y i‖^2) - deriv φ (‖y j‖^2)) x =
    2 * (deriv (deriv φ) (‖x i‖^2) + deriv (deriv φ) (‖x j‖^2)) * cross (x i) (x j) k := by
  have hd : ContDiff ℝ 1 (deriv φ) := by
    have hs : ContDiff ℝ (1 + 1) φ := by simpa only [one_add_one_eq_two] using hc
    rw [contDiff_succ_iff_deriv] at hs
    tauto
  have hdiff := hd.differentiable one_ne_zero
  let F := fun y : Gas n => deriv φ (‖y i‖^2) - deriv φ (‖y j‖^2)
  have evalSq (r : Idx n) : Differentiable ℝ (fun y : Gas n => ‖y r‖ ^ 2) :=
    (ContinuousLinearMap.proj r : Gas n →L[ℝ] V).differentiable.norm_sq (𝕜 := ℝ)
  have hF : Differentiable ℝ F := (hdiff.comp (evalSq i)).sub (hdiff.comp (evalSq j))
  let y := pairDirection i j k x
  have ht : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x)
  have h' : HasDerivAt (fun t : ℝ => F (x + t • y)) (fderiv ℝ F x y) 0 := by
    simpa only [Function.comp_def,zero_smul,add_zero] using
      (hF (x + (0:ℝ) • y)).hasFDerivAt.comp_hasDerivAt (0:ℝ) ht
  refine (h'.unique ((radial_line hdiff x y i).sub (radial_line hdiff x y j))).trans ?_
  by_cases hij : i = j
  · subst j
    have hzero : cross (x i) (x i) = 0 := by unfold cross; rw [cross_self]; rfl
    simp [hzero]
  obtain ⟨hi,hj⟩ := radial_cross_pairing k (x i) (x j)
  have hyi : y i = cross (axis k) (x i - x j) := by
    simp [y,pairDirection,pushPair,hij,Ne.symm hij]
  have hyj : y j = -cross (axis k) (x i - x j) := by
    simp [y,pairDirection,pushPair,hij,Ne.symm hij]
  rw [hyi,hyj,inner_neg_right,hi,hj]
  ring

end Landau
