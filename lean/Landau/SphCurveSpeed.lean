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

private theorem speed_dot_comm (p q : Gas n) :
    dot p q = dot q p := by
  unfold dot
  refine Finset.sum_congr rfl ?_
  intro i _
  apply real_inner_comm

private theorem speed_dot_right (p q r : Gas n) (s : ℝ) :
    dot p (q + s • r) = dot p q + s * dot p r := by
  change dual p (q + s • r) = dual p q + s * dual p r
  rw [map_add, map_smul, smul_eq_mul]

private theorem speed_dot_left (p q r : Gas n) (s : ℝ) :
    dot (p + s • q) r = dot p r + s * dot q r := by
  rw [speed_dot_comm (p + s • q) r, speed_dot_right,
    speed_dot_comm r p, speed_dot_comm r q]

private theorem speed_dot_reflect (p u x : Gas n) :
    dot p (reflect u x) =
      dot p x - (2 * dot u x / dot u u) * dot p u := by
  change dual p (x - (2 * dot u x / dot u u) • u) =
    dual p x - (2 * dot u x / dot u u) * dual p u
  rw [map_sub, map_smul, smul_eq_mul]

private theorem speed_steer (u v : Gas n) :
    HasDerivAt (steer u v) ((dot u u / 2) • v) 0 := by
  have ha : HasDerivAt (fun t : ℝ => t * (dot u u / 2)) (dot u u / 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (dot u u / 2)
  have h := (hasDerivAt_const (0 : ℝ) u).add
    (ha.smul (hasDerivAt_const (0 : ℝ) v))
  simp only [smul_zero, zero_add, add_zero] at h
  exact h

private theorem speed_numerator (u v y : Gas n) :
    HasDerivAt (fun t => 2 * dot (steer u v t) y)
      (dot u u * dot v y) 0 := by
  have ha : HasDerivAt (fun t : ℝ => t * (dot u u / 2)) (dot u u / 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (dot u u / 2)
  have h := ((hasDerivAt_const (0 : ℝ) (dot u y)).add
    (ha.mul_const (dot v y))).const_mul (2 : ℝ)
  rw [show (2 : ℝ) * (0 + dot u u / 2 * dot v y) =
    dot u u * dot v y by ring] at h
  simp only [steer, speed_dot_left]
  exact h

private theorem speed_denominator (huv : dot u v = 0) :
    HasDerivAt (fun t => dot (steer u v t) (steer u v t)) 0 0 := by
  have hvu : dot v u = 0 := (speed_dot_comm v u).trans huv
  let a : ℝ → ℝ := fun t => t * (dot u u / 2)
  have ha : HasDerivAt a (dot u u / 2) 0 := by
    simpa [a] using (hasDerivAt_id (0 : ℝ)).mul_const (dot u u / 2)
  have ha0 : a 0 = 0 := by simp [a]
  have he : (fun t => dot (steer u v t) (steer u v t)) =
      (fun t => dot u u + (a t * a t) * dot v v) := by
    funext t
    change dot (u + a t • v) (u + a t • v) =
      dot u u + (a t * a t) * dot v v
    rw [speed_dot_left, speed_dot_right, speed_dot_right, huv, hvu]
    ring
  rw [he]
  have h := (hasDerivAt_const (0 : ℝ) (dot u u)).add
    ((ha.mul ha).mul_const (dot v v))
  simp only [ha0, zero_mul, mul_zero, zero_add, add_zero] at h
  exact h

private theorem speed_quotient (hu : 0 < dot u u) (huv : dot u v = 0)
    (x : Gas n) :
    HasDerivAt (fun t => 2 * dot (steer u v t) (reflect u x) /
      dot (steer u v t) (steer u v t)) (dot v x) 0 := by
  have hs0 : steer u v 0 = u := by simp [steer]
  have hvu : dot v u = 0 := (speed_dot_comm v u).trans huv
  have hvx : dot v (reflect u x) = dot v x := by
    rw [speed_dot_reflect, hvu, mul_zero, sub_zero]
  have hd0 : dot (steer u v 0) (steer u v 0) ≠ 0 := by
    rw [hs0]
    exact hu.ne'
  have h := (speed_numerator u v (reflect u x)).div
    (speed_denominator huv) hd0
  simp only [hs0, hvx, mul_zero, sub_zero] at h
  have he : dot u u * dot v x * dot u u / dot u u ^ 2 = dot v x := by
    field_simp [hu.ne'] <;> ring
  rw [he] at h
  exact h

theorem curve_speed (hu : 0 < dot u u) (huv : dot u v = 0) (x : Gas n) :
    HasDerivAt (fun t => curve u v t x) (wedge u v x) 0 := by
  have hs0 : steer u v 0 = u := by simp [steer]
  have hux : dot u (reflect u x) = -dot u x := by
    rw [speed_dot_reflect, div_mul_cancel₀ _ hu.ne']
    ring
  have hc : (2 * dot u (reflect u x) / dot u u) * (dot u u / 2) =
      -dot u x := by
    rw [hux]
    field_simp [hu.ne'] <;> ring
  have hp : HasDerivAt
      (fun t => (2 * dot (steer u v t) (reflect u x) /
        dot (steer u v t) (steer u v t)) • steer u v t)
      ((-dot u x) • v + dot v x • u) 0 := by
    have h := (speed_quotient hu huv x).smul (speed_steer u v)
    simp only [hs0, ← mul_smul, hc] at h
    first
    | exact h
    | rw [add_comm]
      exact h
  have hw : wedge u v x = 0 - ((-dot u x) • v + dot v x • u) := by
    change dot u x • v - dot v x • u = _
    rw [neg_smul]
    abel
  rw [hw]
  exact (hasDerivAt_const (0 : ℝ) (reflect u x)).sub hp

end SphereCalculus

end Landau
