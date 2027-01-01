-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SphereData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace SphereCalculus
variable {n : ℕ} {x u v : Gas n} {q g : Field n} {b : ℝ → ℝ}
variable {ι : Type} [Fintype ι] {w : ι → Gas n}

private lemma accel_dot_comm (u v : Gas n) : dot u v = dot v u := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  apply real_inner_comm

private lemma accel_wedge_apply (u v y : Gas n) :
    wedge u v y = dot u y • v - dot v y • u := by
  rfl

private def accelTerm (f : Gas n →L[ℝ] ℝ) (x u v : Gas n) : ℝ :=
  dot u x * (dot u v * f v - dot v v * f u)

private lemma accel_pair (f : Gas n →L[ℝ] ℝ) (x u v : Gas n) :
    f (wedge u v (wedge u v x)) =
      accelTerm f x u v + accelTerm f x v u := by
  rw [accel_wedge_apply u v x]
  simp only [map_sub, map_smul, smul_eq_mul]
  simp only [accel_wedge_apply, map_sub, map_smul, smul_eq_mul, accelTerm]
  ring

private lemma accel_reconstruct (f : Gas n →L[ℝ] ℝ) {y : Gas n}
    (hy : ∑ i, dot (w i) y • w i = y) :
    (∑ i, dot (w i) y * f (w i)) = f y := by
  simpa only [map_sum, map_smul, smul_eq_mul] using
    congrArg (fun z : Gas n => f z) hy

private lemma accel_cross (hw : Law w) (f : Gas n →L[ℝ] ℝ) (i : ι) :
    (∑ j, dot (w i) (w j) * f (w j)) = f (w i) := by
  have hc : center (w i) = w i := by
    have hz : (∑ k, w i k) = 0 := hw.1 i
    funext k
    simp [center, hz]
  calc
    _ = ∑ j, dot (w j) (w i) * f (w j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [accel_dot_comm (w i) (w j)]
    _ = f (w i) :=
      accel_reconstruct (w := w) f ((hw.2.1 (w i)).trans hc)

private lemma accel_half (hw : Law w) (hv : ∑ i, dot (w i) x • w i = x)
    (f : Gas n →L[ℝ] ℝ) :
    (∑ i, ∑ j, accelTerm f x (w i) (w j)) =
      (1 - 3 * (Count n - 1)) * f x := by
  have hrow : ∀ i, (∑ j, accelTerm f x (w i) (w j)) =
      (1 - 3 * (Count n - 1)) * (dot (w i) x * f (w i)) := by
    intro i
    unfold accelTerm
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, accel_cross hw f i,
      ← Finset.sum_mul, hw.2.2]
    ring
  simp only [hrow]
  rw [← Finset.mul_sum, accel_reconstruct (w := w) f hv]

theorem sum_accel (hw : Law w) (hv : ∑ i, dot (w i) x • w i = x)
    (f : Gas n →L[ℝ] ℝ) :
    (∑ i, ∑ j, f (wedge (w i) (w j) (wedge (w i) (w j) x))) =
      -2 * (3 * (Count n - 1) - 1) * f x := by
  have hswap :
      (∑ i, ∑ j, accelTerm f x (w j) (w i)) =
        ∑ i, ∑ j, accelTerm f x (w i) (w j) := by
    rw [Finset.sum_comm]
  simp only [accel_pair, Finset.sum_add_distrib]
  rw [hswap, accel_half hw hv f]
  ring

end SphereCalculus

end Landau
