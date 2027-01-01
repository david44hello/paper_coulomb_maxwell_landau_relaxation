-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SquareFields

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private def rcCoord {n : ℕ} (i : Idx n) (a : Fin 3) : Gas n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x : Gas n => x i a
      map_add' := by intro x y; rfl
      map_smul' := by intro c x; rfl }

private lemma rcCoord_apply {n : ℕ} (i : Idx n) (a : Fin 3) (x : Gas n) :
    rcCoord i a x = x i a := by
  rfl

private lemma rcDiff {n : ℕ} (i j : Idx n) (a b : Fin 3) (x d : Gas n) :
    fderiv ℝ (fun y : Gas n => y i a * y j b - y i b * y j a) x d =
      (d i a * x j b + x i a * d j b) -
      (d i b * x j a + x i b * d j a) := by
  have hc (p : Idx n) (q : Fin 3) :
      HasFDerivAt (fun y : Gas n => y p q) (rcCoord p q) x :=
    (rcCoord p q).hasFDerivAt
  have hd := ((hc i a).mul (hc j b)).sub ((hc i b).mul (hc j a))
  refine (congrArg (fun L : Gas n →L[ℝ] ℝ => L d) hd.fderiv).trans ?_
  simp [rcCoord_apply] <;> ring

private lemma rcCross0 (v w : V) :
    cross v w 0 = v 1 * w 2 - v 2 * w 1 := by
  rfl

private lemma rcCross1 (v w : V) :
    cross v w 1 = v 2 * w 0 - v 0 * w 2 := by
  rfl

private lemma rcCross2 (v w : V) :
    cross v w 2 = v 0 * w 1 - v 1 * w 0 := by
  rfl

private lemma rcAxis (k a : Fin 3) :
    axis k a = (Pi.single k (1 : ℝ) : Fin 3 → ℝ) a := by
  rfl

private lemma rcSub (v w : V) (a : Fin 3) :
    (v - w) a = v a - w a := by
  rfl

private lemma rcNeg (v : V) (a : Fin 3) :
    (-v) a = -(v a) := by
  rfl

theorem radial_cross {n : ℕ} (i j : Idx n) (x : Gas n) :
    (∑ k, along (pairDirection i j k) (fun y => cross (y i) (y j) k) x) =
      -2*(‖x i‖^2 - ‖x j‖^2) := by
  by_cases hij : i = j
  · subst j
    simp [along, pairDirection, pushPair]
  have hi (k : Fin 3) :
      pairDirection i j k x i = cross (axis k) (x i - x j) := by
    simp [pairDirection, pushPair, hij, Ne.symm hij]
  have hj (k : Fin 3) :
      pairDirection i j k x j = -cross (axis k) (x i - x j) := by
    simp [pairDirection, pushPair, hij, Ne.symm hij]
  rw [Fin.sum_univ_three]
  simp only [along, rcCross0, rcCross1, rcCross2, rcDiff]
  simp only [hi, hj, rcNeg, rcCross0, rcCross1, rcCross2, rcSub,
    rcAxis, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp +decide [Pi.single_apply] <;> ring

end Landau
