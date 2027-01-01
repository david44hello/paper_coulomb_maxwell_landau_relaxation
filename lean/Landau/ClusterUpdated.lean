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

private lemma sum_change_at {ι E : Type*} [Fintype ι] [AddCommGroup E]
    (x y : ι → E) (i : ι) (he : ∀ j, j ≠ i → x j = y j) :
    (∑ j, x j) - (∑ j, y j) = x i - y i := by
  classical
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_single i ?_ ?_
  · intro j _ hj
    rw [he j hj, sub_self]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private lemma sq_norm_change (x y : V) (b c : ℝ)
    (hd : ‖x - y‖ ≤ b) (hs : ‖x‖ + ‖y‖ ≤ c) :
    ‖y‖ ^ 2 - ‖x‖ ^ 2 ≤ b * c := by
  have hb : 0 ≤ b := (norm_nonneg (x - y)).trans hd
  have hd' : ‖y‖ - ‖x‖ ≤ b := by
    have ht := (abs_le.mp ((abs_norm_sub_norm_le x y).trans hd)).1
    linarith only [ht]
  calc
    ‖y‖ ^ 2 - ‖x‖ ^ 2 = (‖y‖ - ‖x‖) * (‖x‖ + ‖y‖) := by ring
    _ ≤ b * c := mul_le_mul hd' hs (by positivity) hb

private lemma data_sum_norm_bound (z : Data A) (hz : ∀ j, ‖z j‖ ≤ 2 * R) :
    ‖∑ j, z j‖ ≤ (A.card : ℝ) * (2 * R) := by
  calc
    ‖∑ j, z j‖ ≤ ∑ j, ‖z j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : ↥A, 2 * R := Finset.sum_le_sum (fun j _ => hz j)
    _ = (A.card : ℝ) * (2 * R) := by simp [nsmul_eq_mul]

theorem used_difference (r : Frame A m) (h : Regime R δ a)
    (hs : (A.card : ℝ) ≤ Count m) (x y : Data A) (i : ↥A)
    (hx : ∀ j, ‖x j‖ ≤ 2*R) (hy : ∀ j, ‖y j‖ ≤ 2*R)
    (he : ∀ j, j ≠ i → x j = y j) (hi : ‖x i-y i‖ ≤ 4*δ) :
    used m y - used m x ≤ 100 := by
  have hsmall : 4 * δ * (4 * R) ≤ 4 := by
    calc
      4 * δ * (4 * R) = 16 * (R * δ) := by ring
      _ ≤ 4 := by linarith only [h.scale, h.aspect]
  have hobs : observed y - observed x ≤ 4 := by
    unfold observed
    rw [sum_change_at (fun j => ‖y j‖ ^ 2) (fun j => ‖x j‖ ^ 2) i
      (fun j hj => by rw [he j hj])]
    exact (sq_norm_change (x i) (y i) (4 * δ) (4 * R) hi
      (by linarith only [hx i, hy i])).trans hsmall
  have hdiff : ‖(∑ j, x j) - (∑ j, y j)‖ ≤ 4 * δ := by
    rw [sum_change_at x y i he]
    exact hi
  have hsum : ‖∑ j, x j‖ + ‖∑ j, y j‖ ≤ 4 * R * (A.card : ℝ) := by
    calc
      _ ≤ (A.card : ℝ) * (2 * R) + (A.card : ℝ) * (2 * R) :=
        add_le_add (data_sum_norm_bound x hx) (data_sum_norm_bound y hy)
      _ = 4 * R * (A.card : ℝ) := by ring
  have hm : 0 < Count m := by
    unfold Count
    positivity
  have hmom :
      ‖∑ j, y j‖ ^ 2 / Count m - ‖∑ j, x j‖ ^ 2 / Count m ≤ 4 := by
    rw [← sub_div, div_le_iff₀ hm]
    calc
      ‖∑ j, y j‖ ^ 2 - ‖∑ j, x j‖ ^ 2 ≤
          (4 * δ) * (4 * R * (A.card : ℝ)) :=
        sq_norm_change (∑ j, x j) (∑ j, y j) _ _ hdiff hsum
      _ = (4 * δ * (4 * R)) * (A.card : ℝ) := by ring
      _ ≤ 4 * Count m := mul_le_mul hsmall hs (by positivity) (by norm_num)
  unfold used
  linarith only [hobs, hmom]

end Cluster

end Landau
