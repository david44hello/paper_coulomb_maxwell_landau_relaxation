-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TensorPiWindow
public import Landau.TensorFunctionL2
public import Landau.TensorGradientL2
public import Landau.TensorTestLine
public import Landau.TensorCompactTest
public import Landau.TensorCoordMem
public import Landau.TensorPointProduct
public import Landau.ClusterFubini

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Tensor

variable {n : ℕ} {f : V → ℝ} {g : V → V} {R : ℝ} {φ : Field n}

private theorem slice_identity (hw : WeakRoot f g) (hs : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (i : Idx n) (j : Fin 3) (x : Gas n) :
    (∫ t, rootProduct f (Function.update x i t) *
      fderiv ℝ φ (Function.update x i t) (Pi.single i (EuclideanSpace.single j 1))) =
      ∫ t, -(gradProduct f g (Function.update x i t) i j * φ (Function.update x i t)) := by
  let q (t : V) := φ (Function.update x i t)
  let B := ∏ k ∈ Finset.univ.erase i, √(f (x k))
  obtain ⟨hq,ht,hd⟩ := test_line hs hc x i
  let a := EuclideanSpace.single j (1 : ℝ)
  have he (t : V) : rootProduct f (Function.update x i t) *
      fderiv ℝ φ (Function.update x i t) (Pi.single i a) =
      B * (√(f t) * fderiv ℝ q t a) := by
    rw [(line_product f g x i t).1,mul_assoc]
    exact congrArg (fun z : ℝ => B * (√(f t) * z)) (hd t a).symm
  have he' (t : V) : -(gradProduct f g (Function.update x i t) i j * φ (Function.update x i t)) =
      -(B * (q t * g t j)) := by
    rw [(line_product f g x i t).2]
    change -(B * g t j * q t) = _
    ring
  simp_rw [he', integral_neg, integral_const_mul]
  change (∫ t, rootProduct f (Function.update x i t) *
      fderiv ℝ φ (Function.update x i t) (Pi.single i a)) = _
  simp_rw [he,integral_const_mul]
  rw [show (∫ t, √(f t) * fderiv ℝ q t a) = -(∫ t, q t * g t j) from
      hw.2.2 q hq ht j, mul_neg]

/-- Weak differentiation on a product, including arbitrary representatives
of the local square-integrable gradient. -/
theorem weak_product : TensorRule := by
  intro f g hw n
  have hu (R : ℝ) : MemLp (rootProduct (n:=n) f) 2
      ((flatVol n).restrict (Metric.ball (0:Gas n) R)) := by
    rw [pi_window]
    exact product_mem _ (hw.1 R) n
  have hg (i : Idx n) (R : ℝ) : MemLp (fun x => gradProduct f g x i) 2
      ((flatVol n).restrict (Metric.ball (0:Gas n) R)) := by
    rw [pi_window]
    exact gradient_mem _ (hw.1 R) (hw.2.1 R) i
  refine ⟨hu,hg,?_⟩
  intro φ hs hc i j
  let a : Gas n := Pi.single i (EuclideanSpace.single j 1)
  let d : Field n := fun x => fderiv ℝ φ x a
  have hd : Continuous d := (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd' : HasCompactSupport d := by
    have hdf : HasCompactSupport (fderiv ℝ φ) := by
      apply HasCompactSupport.fderiv
      exact hc
    change IsCompact (closure (Function.support (fderiv ℝ φ))) at hdf
    change IsCompact (closure (Function.support d))
    refine hdf.of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro x hx
    exact fun h => hx (by change fderiv ℝ φ x = 0 at h; simp [d,h])
  have hleft := local_test_mul hu hd hd'
  have hright := (local_test_mul (fun R => mem_coord (hg i R) j) hs.continuous hc).neg
  have h := slice_identity hw hs hc i j
  simp_rw [mul_comm (φ _) (gradProduct f g _ i j),← integral_neg]
  exact le_antisymm (Cluster.replace_coordinate i hleft hright (fun x => (h x).le))
    (Cluster.replace_coordinate i hright hleft (fun x => (h x).ge))

end Tensor

end Landau
