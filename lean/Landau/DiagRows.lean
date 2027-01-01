-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Frame

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Pythagoras for three orthonormal rows, in coordinates. -/
private lemma frame_sum_sq {ι : Type*} [Fintype ι] (u v w : ι → ℝ) (a b c : ℝ)
    (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1) (hw : ∑ i, w i ^ 2 = 1)
    (huv : ∑ i, u i * v i = 0) (huw : ∑ i, u i * w i = 0)
    (hvw : ∑ i, v i * w i = 0) :
    ∑ i, (a * u i + b * v i + c * w i) ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  have hexp : ∑ i, (a * u i + b * v i + c * w i) ^ 2 =
      ∑ i, (a ^ 2 * u i ^ 2 + b ^ 2 * v i ^ 2 + c ^ 2 * w i ^ 2 +
        (2 * a * b) * (u i * v i) + (2 * a * c) * (u i * w i) +
        (2 * b * c) * (v i * w i)) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hexp]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hu, hv, hw, huv, huw, hvw]
  ring

private lemma row_sum_sq {n : ℕ} (u : Row n) (hu : ‖u‖ = 1) :
    ∑ i, u i ^ 2 = 1 := by
  have hnorm := EuclideanSpace.real_norm_sq_eq u
  rw [hu, one_pow] at hnorm
  exact hnorm.symm

private lemma row_sum_mul {n : ℕ} (u v : Row n) (huv : inner ℝ u v = 0) :
    ∑ i, u i * v i = 0 := by
  have hinner : inner ℝ u v = ∑ i, u i * v i := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  exact hinner.symm.trans huv

private lemma assemble_inner {n : ℕ} (C : Spectrum) (u v w : Row n) (z : V)
    (i : Idx n) :
    inner ℝ (assemble C u v w i) z =
      (√(Count n * C.first) * inner ℝ (C.e 0) z) * u i +
      (√(Count n * C.second) * inner ℝ (C.e 1) z) * v i +
      (√(Count n * C.third) * inner ℝ (C.e 2) z) * w i := by
  simp only [assemble, inner_add_left, real_inner_smul_left]
  ring

theorem frame_second {n : ℕ} (C : Spectrum) (u v w : Row n)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (huv : inner ℝ u v = 0) (huw : inner ℝ u w = 0) (hvw : inner ℝ v w = 0)
    (z : V) :
    (∑ i, inner ℝ (assemble C u v w i) z ^ 2) / Count n =
      C.first * inner ℝ (C.e 0) z ^ 2 + C.second * inner ℝ (C.e 1) z ^ 2 +
      C.third * inner ℝ (C.e 2) z ^ 2 := by
  have hcount : 0 < Count n := Nat.cast_pos.mpr (Nat.succ_pos (n + 1))
  have hthird : 0 < C.third := C.full
  have hsecond : 0 < C.second := hthird.trans C.ordered.1
  have hfirst : 0 < C.first := hsecond.trans C.ordered.2
  have sqFirst : (√(Count n * C.first)) ^ 2 = Count n * C.first :=
    Real.sq_sqrt (mul_pos hcount hfirst).le
  have sqSecond : (√(Count n * C.second)) ^ 2 = Count n * C.second :=
    Real.sq_sqrt (mul_pos hcount hsecond).le
  have sqThird : (√(Count n * C.third)) ^ 2 = Count n * C.third :=
    Real.sq_sqrt (mul_pos hcount hthird).le
  have hsum : ∑ i, inner ℝ (assemble C u v w i) z ^ 2 =
      (√(Count n * C.first) * inner ℝ (C.e 0) z) ^ 2 +
      (√(Count n * C.second) * inner ℝ (C.e 1) z) ^ 2 +
      (√(Count n * C.third) * inner ℝ (C.e 2) z) ^ 2 :=
    (Finset.sum_congr rfl fun i _ => by rw [assemble_inner C u v w z i]).trans
      (frame_sum_sq (fun i => u i) (fun i => v i) (fun i => w i) _ _ _
        (row_sum_sq u hu) (row_sum_sq v hv) (row_sum_sq w hw)
        (row_sum_mul u v huv) (row_sum_mul u w huw) (row_sum_mul v w hvw))
  rw [hsum, div_eq_iff hcount.ne']
  simp only [mul_pow, sqFirst, sqSecond, sqThird]
  ring

end Landau
