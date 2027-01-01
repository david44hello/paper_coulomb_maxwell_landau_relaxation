-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SampleAxes

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma axis_coefficient {n : ℕ} (x : Gas n) (e : V) (i : Idx n) :
    √(Count n * axisVal x e) * normalizedAxis x e i = inner ℝ e (x i) := by
  have hs : Count n * axisVal x e = ‖spatialRow x e‖ ^ 2 := by
    rw [axisVal, mul_comm, div_mul_cancel₀ _ (count_pos n).ne']
  rw [hs, Real.sqrt_sq (norm_nonneg _)]
  change ‖spatialRow x e‖ * (‖spatialRow x e‖⁻¹ * spatialRow x e i) =
    spatialRow x e i
  by_cases h : spatialRow x e = 0
  · simp [h]
  · rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_mul]

private lemma axes_sum (C : Spectrum) (z : V) :
    z = inner ℝ (C.e 0) z • C.e 0 + inner ℝ (C.e 1) z • C.e 1 +
      inner ℝ (C.e 2) z • C.e 2 := by
  have hd : Fintype.card (Fin 3) = Module.finrank ℝ V := by
    simp [V]
  have hsp := C.ortho.linearIndependent.span_eq_top_of_card_eq_finrank hd
  let b : OrthonormalBasis (Fin 3) ℝ V := OrthonormalBasis.mk C.ortho hsp.ge
  have he : ⇑b = C.e := by
    simp [b]
  simpa only [OrthonormalBasis.repr_apply_apply, he, Fin.sum_univ_three,
    add_assoc] using (b.sum_repr z).symm

theorem axes_expansion {n : ℕ} {x : Gas n} (C : Spectrum)
    (ha : C.first = axisVal x (C.e 0)) (hb : C.second = axisVal x (C.e 1))
    (hc : C.third = axisVal x (C.e 2)) :
    x = assemble C (normalizedAxis x (C.e 0)) (normalizedAxis x (C.e 1))
      (normalizedAxis x (C.e 2)) := by
  funext i
  unfold assemble
  rw [ha, hb, hc, axis_coefficient, axis_coefficient, axis_coefficient]
  exact axes_sum C (x i)

end Landau
