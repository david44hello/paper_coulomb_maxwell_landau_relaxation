-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.OrbitDerivative
public import Landau.FrameAlign

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

theorem frame_variation (C : Spectrum) {f : Field n}
    (hf : ContDiff ℝ ∞ f) (hconst : FrameConstant C f)
    {u v w a : Row n} (hu : u ∈ rowSphere []) (hv : v ∈ rowSphere [u])
    (hw : w ∈ rowSphere [u,v]) (hc : (∑ i, a i) = 0) (ho : inner ℝ a u = 0) :
    let z := sphereGrad f (assemble C u v w)
    √C.first * inner ℝ a (frameGradient C z 0) =
      √C.second * inner ℝ a v * inner ℝ u (frameGradient C z 1) +
      √C.third * inner ℝ a w * inner ℝ u (frameGradient C z 2) := by
  let y := fun t : ℝ => direction [] (u + t • a)
  obtain ⟨h0,hunit,hd,_⟩ := direction_velocity hu hc ho (by simp)
  have huv := hv.2.2 u (by simp)
  have huw := hw.2.2 u (by simp)
  let b := -(inner ℝ a v) • u
  let c := -(inner ℝ a w) • u
  let X := fun t => assemble C (y t) (align u (y t) v) (align u (y t) w)
  have hi (t) : f (X t) = f (assemble C u v w) := by
    have hs := moved_frame hu hv hw (hunit t)
    exact (hconst _ _ _ hu hv hw _ _ _ (hunit t) hs.1 hs.2).symm
  have hnorm : X 0 = assemble C u v w := by
    change y 0 = u at h0
    unfold X
    rw [h0,align_start huv,align_start huw]
  have hx : HasDerivAt X (assemble C a b c) 0 :=
    assembly_derivative C hd (align_velocity hu.1 huv h0 hd) (align_velocity hu.1 huw h0 hd)
  have h := (hf.differentiable (by simp) (X 0)).hasFDerivAt.comp_hasDerivAt 0 hx
  have hzero : fderiv ℝ f (X 0) (assemble C a b c) = 0 := by
    have hh : f ∘ X = fun _ => f (assemble C u v w) := funext hi
    rw [hh] at h
    exact h.unique (hasDerivAt_const _ _)
  have hsum (d : ℝ) : ∑ i, (d • u) i = 0 := by
    change (∑ i, d*u i) = 0
    rw [← Finset.mul_sum,hu.2.1,mul_zero]
  have hperp (z : Row n) (hz : inner ℝ u z = 0) (d : ℝ) :
      inner ℝ z (d • u) = 0 := by rw [inner_smul_right,real_inner_comm,hz,mul_zero]
  have ht := assemble_tangent C u v w a b c hc (hsum _) (hsum _)
    (by rw [real_inner_comm]; exact ho) (hperp v huv _) (hperp w huw _)
  rw [hnorm,tangent_derivative f ht,spatial_work] at hzero
  have he := (mul_eq_zero.mp hzero).resolve_left (Real.sqrt_pos.mpr (count_pos n)).ne'
  unfold b c at he
  rw [real_inner_smul_left,real_inner_smul_left] at he
  dsimp only
  linarith only [he]

end Landau
