-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

private lemma sqrt_cube_bounds {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (b - a) * √b ≤ (√b)^3 - (√a)^3 ∧
    (√b)^3 - (√a)^3 ≤ 2 * √b * (b - a) := by
  have hd : 0 ≤ √b - √a := sub_nonneg.mpr (Real.sqrt_le_sqrt hab)
  have hs : (√b)^2 - (√a)^2 = b - a := by
    rw [Real.sq_sqrt (ha.trans hab), Real.sq_sqrt ha]
  rw [← hs]
  constructor
  · calc
      ((√b)^2 - (√a)^2) * √b ≤
          ((√b)^2 - (√a)^2) * √b + (√b - √a) * (√a)^2 :=
        le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg _))
      _ = (√b)^3 - (√a)^3 := by ring
  · calc
      (√b)^3 - (√a)^3 ≤
          (√b)^3 - (√a)^3 +
            (√b - √a) * ((√b)^2 + (√b - √a) * √a) :=
        le_add_of_nonneg_right (mul_nonneg hd
          (add_nonneg (sq_nonneg _) (mul_nonneg hd (Real.sqrt_nonneg a))))
      _ = 2 * √b * ((√b)^2 - (√a)^2) := by ring

theorem shell_volume_ratio (hn : 100 ≤ N) :
    0 < (√(2*N+3))^3 - (√(2*N+1))^3 ∧
    (√(2*N+5))^3 - (√(2*N))^3 ≤
      20*((√(2*N+3))^3 - (√(2*N+1))^3) := by
  have h3 : 0 < 2*N+3 := by linarith
  have hpos : 0 < √(2*N+3) := Real.sqrt_pos.mpr h3
  have hinner := (sqrt_cube_bounds (a := 2*N+1) (b := 2*N+3)
    (by linarith) (by linarith)).1
  have houter := (sqrt_cube_bounds (a := 2*N) (b := 2*N+5)
    (by linarith) (by linarith)).2
  rw [show 2*N+3 - (2*N+1) = 2 by ring] at hinner
  rw [show 2*N+5 - 2*N = 5 by ring] at houter
  have hcomp : √(2*N+5) ≤ 2 * √(2*N+3) := by
    calc
      √(2*N+5) ≤ √((2 * √(2*N+3))^2) := by
        apply Real.sqrt_le_sqrt
        rw [mul_pow, Real.sq_sqrt h3.le]
        linarith
      _ = 2 * √(2*N+3) := Real.sqrt_sq (by positivity)
  constructor
  · linarith only [hinner, hpos]
  · linarith only [houter, hinner, hcomp, hpos]

end Sharp

end Landau
