-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}
open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

private lemma slack_log_bound {N X Y c : ℝ}
    (hN : 0 < N) (hx : X ≤ N) (hy : Y ≤ N)
    (hd : Y - X ≤ 100) (hc : 0 ≤ c) (hc' : c ≤ 3 * N / 2) :
    c * (log (1 - X / (3 * N)) - log (1 - Y / (3 * N))) ≤ 100 := by
  have h3 : 0 < 3 * N := by positivity
  have hX : 0 < 3 * N - X := by linarith
  have hY : 0 < 3 * N - Y := by linarith
  have hslack (z : ℝ) :
      1 - z / (3 * N) = (3 * N - z) / (3 * N) := by
    rw [sub_div, div_self h3.ne']
  have hratio :
      (3 * N - X) / (3 * N - Y) - 1 = (Y - X) / (3 * N - Y) := by
    symm
    rw [show Y - X = (3 * N - X) - (3 * N - Y) by ring,
      sub_div, div_self hY.ne']
  have hlog := Real.log_le_sub_one_of_pos (div_pos hX hY)
  rw [Real.log_div hX.ne' hY.ne', hratio] at hlog
  have hdiff :
      log (1 - X / (3 * N)) - log (1 - Y / (3 * N)) ≤
        (Y - X) / (3 * N - Y) := by
    rw [hslack X, hslack Y, Real.log_div hX.ne' h3.ne',
      Real.log_div hY.ne' h3.ne']
    linarith only [hlog]
  calc
    c * (log (1 - X / (3 * N)) - log (1 - Y / (3 * N)))
        ≤ c * ((Y - X) / (3 * N - Y)) :=
          mul_le_mul_of_nonneg_left hdiff hc
    _ = c * (Y - X) / (3 * N - Y) := by rw [mul_div_assoc]
    _ ≤ 100 := by
      apply (div_le_iff₀ hY).2
      linarith only [mul_le_mul_of_nonneg_left hd hc, hc', hy, hN]

theorem ref_distortion (r : Frame A m) (x y : Data A)
    (hx : used m x ≤ Count n) (hy : used m y ≤ Count n)
    (hd : used m y - used m x ≤ 100) :
    reference m x ≤ exp 100 * reference m y := by
  have hN : 0 < Count n := by
    unfold Count
    positivity
  have hm : (2 : ℝ) ≤ Count m := by
    unfold Count
    exact_mod_cast (show 2 ≤ m + 2 by omega)
  have hcard : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
  have hc : 0 ≤ (Peel.dim n - 3 * (A.card : ℝ) - 2) / 2 := by
    unfold Peel.dim
    linarith only [r.count, hm]
  have hc' : (Peel.dim n - 3 * (A.card : ℝ) - 2) / 2 ≤
      3 * Count n / 2 := by
    unfold Peel.dim
    linarith only [hcard]
  have hbound := slack_log_bound hN hx hy hd hc hc'
  have hlog : logRef m x ≤ 100 + logRef m y := by
    unfold logRef
    linarith only [hbound]
  have hx' : used m x < 3 * Count n := by linarith
  have hy' : used m y < 3 * Count n := by linarith
  simp only [reference, if_pos hx', if_pos hy']
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr hlog

end Cluster

end Landau
