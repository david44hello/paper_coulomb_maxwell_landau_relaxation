-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FrameCollinearity
public import Landau.RowParseval
public import Landau.Diameter

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

def component (z : V) (w : Gas n) : ℝ := ∑ i, inner ℝ z (w i) ^ 2

theorem component_nonnegative (z : V) (w : Gas n) : 0 ≤ component z w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def weightedRows (C : Spectrum) (w : Gas n) : ℝ :=
  3 * C.u * component (C.e 0) w + (C.first + C.third) * component (C.e 1) w +
    (C.first + C.second) * component (C.e 2) w

theorem frame_reduced (C : Spectrum) {u v w : Row n}
    (hu : u ∈ rowSphere []) (hv : v ∈ rowSphere [u]) (hw : w ∈ rowSphere [u,v])
    (z : Gas n) :
    reducedAt (assemble C u v w) z = weightedRows C z := by
  have he := frame_second C u v w hu.1 hv.1 hw.1 (hv.2.2 u (by simp))
    (hw.2.2 u (by simp)) (hw.2.2 v (by simp))
  unfold reducedAt weightedRows component
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he,orthogonal_energy C (z i)]
  unfold Spectrum.u
  linear_combination -(inner ℝ (C.e 1) (z i) ^ 2 + inner ℝ (C.e 2) (z i) ^ 2) * C.trace

def rowWork (l : ℝ) (e : V) (a : Row n) (z : Gas n) : ℝ :=
  √(Count n * l) * ∑ i, a i * inner ℝ e (z i)

theorem work_identity (C : Spectrum) (a b c : Row n) (z : Gas n) :
    (∑ i, inner ℝ (z i) (assemble C a b c i)) =
      rowWork C.first (C.e 0) a z + rowWork C.second (C.e 1) b z +
      rowWork C.third (C.e 2) c z := by
  unfold rowWork assemble
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm,inner_add_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left]
  ring

theorem work_sq {l : ℝ} (hl : 0 ≤ l) {a : Row n} (ha : ‖a‖ ≤ 1)
    (e : V) (z : Gas n) : rowWork l e a z ^ 2 ≤ Count n * l * component e z := by
  have hm := count_pos n
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => a i)
    (fun i => inner ℝ e (z i))
  have h1 : ‖a‖^2 ≤ 1 := by nlinarith [norm_nonneg a]
  rw [← EuclideanSpace.real_norm_sq_eq] at h
  unfold rowWork
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (h.trans (mul_le_of_le_one_left (component_nonnegative e z) h1)) (by positivity)

end Landau
