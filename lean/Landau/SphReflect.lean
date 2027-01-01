-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SphereData
public import Landau.IsotropicTransitive

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace SphereCalculus
variable {n : ℕ} {x u v : Gas n} {q g : Field n} {b : ℝ → ℝ}
variable {ι : Type} [Fintype ι] {w : ι → Gas n}

open scoped RealInnerProductSpace

set_option maxHeartbeats 4000000

private def sphMirror {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (d : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E -
    (innerSL ℝ d).smulRight ((2 / ⟪d, d⟫) • d)

private theorem sphMirror_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (d z : E) :
    sphMirror d z = z - (2 * ⟪d, z⟫ / ⟪d, d⟫) • d := by
  change z - ⟪d, z⟫ • ((2 / ⟪d, d⟫) • d) = _
  rw [show 2 * ⟪d, z⟫ / ⟪d, d⟫ = ⟪d, z⟫ * (2 / ⟪d, d⟫) by
        simp only [div_eq_mul_inv]
        ring,
      mul_smul]

private theorem sphMirror_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (d z : E) (hd : ⟪d, d⟫ ≠ 0) :
    ‖sphMirror d z‖ = ‖z‖ := by
  have he : ⟪sphMirror d z, sphMirror d z⟫ = ⟪z, z⟫ := by
    rw [sphMirror_apply]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      inner_smul_right]
    rw [real_inner_comm z d]
    field_simp [hd] <;> ring
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
  rw [← Real.sqrt_sq (norm_nonneg (sphMirror d z)), he,
    Real.sqrt_sq (norm_nonneg z)]

private theorem sphMirror_sum (d z : Flat n) (hd : (∑ i, d i) = 0) :
    (∑ i, sphMirror d z i) = ∑ i, z i := by
  rw [sphMirror_apply]
  change (∑ i, (z i - (2 * ⟪d, z⟫ / ⟪d, d⟫) • d i)) = ∑ i, z i
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hd, smul_zero, sub_zero]

private theorem sphFlat_inner (u x : Gas n) :
    ⟪(WithLp.toLp 2 u : Flat n), (WithLp.toLp 2 x : Flat n)⟫ =
      dot u x := by
  rfl

theorem reflect_orth (hu : ZeroMean u) (h : dot u u ≠ 0) :
    ∃ U : Isotropic.Op n, Isotropic.Orth U ∧ Isotropic.move U = reflect u := by
  let d : Flat n := WithLp.toLp 2 u
  have hd : ⟪d, d⟫ ≠ 0 := by
    change ⟪(WithLp.toLp 2 u : Flat n), (WithLp.toLp 2 u : Flat n)⟫ ≠ 0
    rw [sphFlat_inner]
    exact h
  have hs : (∑ i, d i) = 0 := hu
  refine ⟨sphMirror d, ⟨fun z => sphMirror_norm d z hd,
    fun z => sphMirror_sum d z hs⟩, ?_⟩
  funext y
  unfold Isotropic.move
  rw [sphMirror_apply]
  change y - (2 * dot u y / dot u u) • u = reflect u y
  rfl

end SphereCalculus

end Landau
