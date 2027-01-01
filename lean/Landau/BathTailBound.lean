-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

theorem fourth_tail (hp : ∀ v, 0 ≤ f v) (hm : Measurable f)
    (hi : Integrable (fun v => ‖v‖^4 * f v) volume) (hl : 0 < L) :
    nlTail f L ≤ (∫ v, ‖v‖^4 * f v) / L := by
  let S : Set V := {v : V | L < ‖v‖^2}
  let g : V → ℝ := fun v => ‖v‖^2 * f v
  have hsq : Measurable (fun v : V => ‖v‖^2) := by
    fun_prop
  have hS : MeasurableSet S := by
    change MeasurableSet {v : V | L < ‖v‖^2}
    exact measurableSet_lt measurable_const hsq
  have hg : Measurable g := hsq.mul hm
  have hgn : ∀ v, 0 ≤ g v := fun v =>
    mul_nonneg (sq_nonneg ‖v‖) (hp v)
  have hbound : ∀ v : V, ‖S.indicator g v‖ ≤ ‖v‖^4 * f v / L := by
    intro v
    by_cases hv : v ∈ S
    · rw [Set.indicator_of_mem hv, Real.norm_of_nonneg (hgn v)]
      change L < ‖v‖^2 at hv
      apply (le_div_iff₀ hl).2
      calc
        g v * L ≤ g v * ‖v‖^2 :=
          mul_le_mul_of_nonneg_left hv.le (hgn v)
        _ = ‖v‖^4 * f v := by
          dsimp [g]
          ring
    · rw [Set.indicator_of_notMem hv, norm_zero]
      exact div_nonneg (mul_nonneg (pow_nonneg (norm_nonneg v) _) (hp v)) hl.le
  have hdiv : Integrable (fun v => ‖v‖^4 * f v / L) volume := by
    simpa only [div_eq_mul_inv] using hi.mul_const L⁻¹
  have hind : Integrable (S.indicator g) volume :=
    hdiv.mono' (hg.indicator hS).aestronglyMeasurable
      (Filter.Eventually.of_forall hbound)
  calc
    nlTail f L = ∫ v, S.indicator g v := by
      rw [integral_indicator hS]
      rfl
    _ ≤ ∫ v, ‖v‖^4 * f v / L := by
      apply integral_mono hind hdiv
      intro v
      exact (le_abs_self (S.indicator g v)).trans
        (by simpa only [Real.norm_eq_abs] using hbound v)
    _ = (∫ v, ‖v‖^4 * f v) / L := by
      simp only [div_eq_mul_inv, integral_mul_const]

end Bath

end Landau
