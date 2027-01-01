-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PrincipalAxesDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace PrincipalAxes

variable {n : ℕ} {x : Gas n} {z e : V} {a : ℝ}

theorem line_shift {g : Gas n → ℝ} (hg : Measurable g)
    (y : Gas n) {t : ℝ} (ht : t ≠ 1) (h : ∀ᵐ x : Gas n ∂volume, g (drawing x y t) ≠ 0) :
    ∀ᵐ x : Gas n ∂volume, g x ≠ 0 := by
  have ht' : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have hshift : MeasurePreserving (fun x : Gas n => x + -(t • y))
      volume volume := by
    apply measurePreserving_add_right
  have hscale : Measurable (fun x : Gas n => (1 - t)⁻¹ • x) := by
    fun_prop
  have hmap : ∀ᵐ x ∂(volume : Measure (Gas n)).map
      ((fun x : Gas n => (1 - t)⁻¹ • x) ∘ (fun x => x + -(t • y))),
      g (drawing x y t) ≠ 0 := by
    rw [← Measure.map_map hscale hshift.measurable, hshift.map_eq,
      Measure.map_addHaar_smul]
    · rw [ae_iff] at h ⊢
      rw [Measure.smul_apply, h]
      simp
    · exact inv_ne_zero ht'
  filter_upwards [ae_of_ae_map (hscale.comp hshift.measurable).aemeasurable hmap] with x hx
  simpa only [Function.comp_apply, drawing, smul_smul, mul_inv_cancel₀ ht',
    one_smul, add_assoc, neg_add_cancel, add_zero] using hx

end PrincipalAxes

end Landau
