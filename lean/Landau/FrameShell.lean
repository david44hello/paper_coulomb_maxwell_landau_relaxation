-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference
public import Landau.Frame

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private theorem frame_norm_sq (C : Spectrum) (a b c : ℝ) :
    ‖a • C.e 0 + b • C.e 1 + c • C.e 2‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  have he : ∀ i j : Fin 3, inner ℝ (C.e i) (C.e j) =
      if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp C.ortho
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, he]
  simp +decide [pow_two]

private theorem scaled_row_energy {n : ℕ} (r : ℝ) (hr : 0 ≤ r)
    (u : Row n) (hu : ‖u‖ = 1) :
    ∑ i, (√r * u i) ^ 2 = r := by
  simp only [mul_pow, Real.sq_sqrt hr]
  rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, hu, one_pow, mul_one]

theorem assembled_shell {n : ℕ} (C : Spectrum) (u v w : Row n)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h1 : ∑ i, u i = 0) (h2 : ∑ i, v i = 0) (h3 : ∑ i, w i = 0) :
    assemble C u v w ∈ shell n := by
  have hN : 0 ≤ Count n := by
    unfold Count
    positivity
  have ht : 0 ≤ C.third := C.full.le
  have hs : 0 ≤ C.second := ht.trans C.ordered.1.le
  have hf : 0 ≤ C.first := hs.trans C.ordered.2.le
  refine ⟨?_, ?_⟩
  · unfold energy assemble
    simp only [frame_norm_sq, Finset.sum_add_distrib]
    rw [scaled_row_energy _ (mul_nonneg hN hf) u hu,
      scaled_row_energy _ (mul_nonneg hN hs) v hv,
      scaled_row_energy _ (mul_nonneg hN ht) w hw,
      ← mul_add, ← mul_add, C.trace, mul_comm]
  · unfold assemble
    simp only [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum,
      h1, h2, h3, mul_zero, zero_smul, add_zero]

end Landau
