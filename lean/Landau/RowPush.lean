-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RowSmooth
public import Landau.AlignDiff
public import Landau.JointRows

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

/-- Center-preserving changes of coordinates transport each conditional
row law to the corresponding rotated row law. -/
def RowEquivariance : Prop :=
  ∀ {n : ℕ} (L : List (Row n)) (U : Row n ≃ₗᵢ[ℝ] Row n),
    (∀ z, (∑ i, U z i) = ∑ i, z i) →
    MeasurePreserving U (rowLaw L) (rowLaw (L.map U))

theorem mean_rotate (h : RowEquivariance) (C : Spectrum) (f : Field n)
    (U : Row n ≃ₗᵢ[ℝ] Row n) (hu : ∀ z, (∑ i, U z i) = ∑ i, z i)
    (u v : Row n) :
    rowMean C f (U u) (U v) = ∫ w, f (assemble C (U u) (U v) (U w)) ∂rowLaw [u,v] := by
  have hs := h [u,v] U hu
  exact (hs.integral_comp U.toHomeomorph.measurableEmbedding
    (fun w => f (assemble C (U u) (U v) w))).symm

theorem mean_two_chart (h : RowEquivariance) (C : Spectrum) (f : Field n)
    {u x y : Row n} (hx : x ∈ rowSphere [u]) (hy : y ∈ rowSphere [u]) :
    rowMean C f u y = ∫ w, f (assemble C u y (align x y w)) ∂rowLaw [u,x] := by
  have hr := mean_rotate h C f (align x y) (align_center hx.2.1 hy.2.1) u x
  have hxu : inner ℝ x u = 0 := by rw [real_inner_comm]; exact hx.2.2 _ (by simp)
  have hyu : inner ℝ y u = 0 := by rw [real_inner_comm]; exact hy.2.2 _ (by simp)
  rw [align_fix hxu hyu, align_self hx.1 hy.1] at hr
  exact hr

theorem mean_one_chart (h : RowEquivariance) (C : Spectrum) {f : Field n} (hf : Continuous f)
    {x y : Row n} (hx : x ∈ rowSphere []) (hy : y ∈ rowSphere []) :
    rowMeanOne C f y =
      ∫ p, f (assemble C y (align x y p.1) (align x y p.2)) ∂jointRows x := by
  let U := align x y
  have hu : ∀ z, (∑ i, U z i) = ∑ i, z i := align_center hx.2.1 hy.2.1
  have hy' : U x = y := align_self hx.1 hy.1
  have hs := h [x] U hu
  have hm := hs.integral_comp U.toHomeomorph.measurableEmbedding (rowMean C f y)
  simp only [List.map_cons,List.map_nil,hy'] at hm
  have ha : Continuous (fun p : Row n × Row n => assemble C y (U p.1) (U p.2)) := by
    clear hm hs hf f
    have hu' : Continuous U := U.continuous
    unfold assemble
    fun_prop
  rw [joint_integral x (f := fun p => f (assemble C y (U p.1) (U p.2))) (hf.comp ha),
    rowMeanOne,← hm]
  apply integral_congr_ae
  exact Eventually.of_forall fun v => by
    have hr := mean_rotate h C f U hu x v
    rw [hy'] at hr
    exact hr

end Landau
