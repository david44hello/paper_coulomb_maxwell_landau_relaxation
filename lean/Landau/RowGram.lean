-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.OrthogonalAction

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- The Gram entry of two coordinate rows is the unnormalized covariance entry. -/
private lemma row_gram_sum {n : ℕ} (x : Gas n) (a b : Fin 3) :
    inner ℝ (rowMatrix x a) (rowMatrix x b) = ∑ i, x i a * x i b := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change inner ℝ (x i a) (x i b) = x i a * x i b
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

theorem row_gram_same {n : ℕ} {x y : Gas n} (h : covariance x = covariance y)
    (a b : Fin 3) :
    inner ℝ (rowMatrix x a) (rowMatrix x b) = inner ℝ (rowMatrix y a) (rowMatrix y b) := by
  have hc : Count n ≠ 0 := (count_pos n).ne'
  have hab : (∑ i, x i a * x i b) / Count n = (∑ i, y i a * y i b) / Count n :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M a b) h
  have hs : (∑ i, x i a * x i b) = ∑ i, y i a * y i b := by
    first
      | exact (div_left_inj₀ hc).mp hab
      | exact (div_left_inj' hc).mp hab
  rw [row_gram_sum, row_gram_sum, hs]

theorem row_centered {n : ℕ} {x : Gas n} (h : x ∈ shell n) (k : Fin 3) :
    ∑ i, rowMatrix x k i = 0 := by
  have hx : energy x = 3 * Count n ∧ ∑ i, x i = 0 := h
  calc
    ∑ i, rowMatrix x k i = ∑ i, (EuclideanSpace.proj k : V →L[ℝ] ℝ) (x i) := rfl
    _ = (EuclideanSpace.proj k : V →L[ℝ] ℝ) (∑ i, x i) := by rw [map_sum]
    _ = 0 := by rw [hx.2, map_zero]

end Landau
