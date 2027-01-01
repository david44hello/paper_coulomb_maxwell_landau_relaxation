-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FrameShell

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private theorem ft_inner (C : Spectrum) (a b c x y z : ℝ) :
    inner ℝ (a • C.e 0 + b • C.e 1 + c • C.e 2) (x • C.e 0 + y • C.e 1 + z • C.e 2)
      = a * x + b * y + c * z := by
  have h := orthonormal_iff_ite.mp C.ortho
  have h00 : inner ℝ (C.e 0) (C.e 0) = (1 : ℝ) := by rw [h 0 0, if_pos rfl]
  have h11 : inner ℝ (C.e 1) (C.e 1) = (1 : ℝ) := by rw [h 1 1, if_pos rfl]
  have h22 : inner ℝ (C.e 2) (C.e 2) = (1 : ℝ) := by rw [h 2 2, if_pos rfl]
  have h01 : inner ℝ (C.e 0) (C.e 1) = (0 : ℝ) := C.ortho.2 (by decide)
  have h02 : inner ℝ (C.e 0) (C.e 2) = (0 : ℝ) := C.ortho.2 (by decide)
  have h10 : inner ℝ (C.e 1) (C.e 0) = (0 : ℝ) := C.ortho.2 (by decide)
  have h12 : inner ℝ (C.e 1) (C.e 2) = (0 : ℝ) := C.ortho.2 (by decide)
  have h20 : inner ℝ (C.e 2) (C.e 0) = (0 : ℝ) := C.ortho.2 (by decide)
  have h21 : inner ℝ (C.e 2) (C.e 1) = (0 : ℝ) := C.ortho.2 (by decide)
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    h00, h11, h22, h01, h02, h10, h12, h20, h21]
  ring

private theorem ft_sum {n : ℕ} (r : ℝ) (a : Row n) (e : V) (h : ∑ i, a i = 0) :
    ∑ i, (r * a i) • e = 0 := by
  rw [← Finset.sum_smul, ← Finset.mul_sum, h, mul_zero, zero_smul]

private theorem ft_diag {n : ℕ} (r : ℝ) (u a : Row n) (h : inner ℝ u a = 0) :
    ∑ i, (r * u i) * (r * a i) = 0 := by
  have h0 := h
  rw [PiLp.inner_apply] at h0
  have h1 : ∑ i, u i * a i = 0 := by
    calc ∑ i, u i * a i = ∑ i, inner ℝ (u i) (a i) :=
          Finset.sum_congr rfl (fun i _ => by
            first
              | simp [mul_comm]
              | exact mul_comm _ _)
      _ = 0 := h0
  calc ∑ i, (r * u i) * (r * a i) = r * r * ∑ i, u i * a i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
    _ = 0 := by rw [h1, mul_zero]

theorem assemble_tangent {n : ℕ} (C : Spectrum) (u v w a b c : Row n)
    (h1 : ∑ i, a i = 0) (h2 : ∑ i, b i = 0) (h3 : ∑ i, c i = 0)
    (hu : inner ℝ u a = 0) (hv : inner ℝ v b = 0) (hw : inner ℝ w c = 0) :
    Tangent (assemble C u v w) (assemble C a b c) := by
  unfold Tangent
  refine ⟨?_, ?_⟩
  · have s1 := ft_sum (√(Count n * C.first)) a (C.e 0) h1
    have s2 := ft_sum (√(Count n * C.second)) b (C.e 1) h2
    have s3 := ft_sum (√(Count n * C.third)) c (C.e 2) h3
    change ∑ i, ((√(Count n * C.first) * a i) • C.e 0 +
      (√(Count n * C.second) * b i) • C.e 1 + (√(Count n * C.third) * c i) • C.e 2) = 0
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, s1, s2, s3]
    simp only [add_zero]
  · have d1 := ft_diag (√(Count n * C.first)) u a hu
    have d2 := ft_diag (√(Count n * C.second)) v b hv
    have d3 := ft_diag (√(Count n * C.third)) w c hw
    have key : ∀ i, inner ℝ (assemble C u v w i) (assemble C a b c i) =
        (√(Count n * C.first) * u i) * (√(Count n * C.first) * a i) +
        (√(Count n * C.second) * v i) * (√(Count n * C.second) * b i) +
        (√(Count n * C.third) * w i) * (√(Count n * C.third) * c i) := fun i =>
      ft_inner C (√(Count n * C.first) * u i) (√(Count n * C.second) * v i)
        (√(Count n * C.third) * w i) (√(Count n * C.first) * a i)
        (√(Count n * C.second) * b i) (√(Count n * C.third) * c i)
    rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib,
      Finset.sum_add_distrib, d1, d2, d3]
    simp only [add_zero]

end Landau
