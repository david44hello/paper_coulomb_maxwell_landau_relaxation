-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem profile_tail {n : ℕ} {f : V → ℝ} {z : Parameters}
    (hp : ∀ᵐ x ∂πN n, 0 ≤ profile f z x) (hi : Integrable (profile f z) (πN n))
    (hz : 0 < total n f z) {L : ℝ}
    (ht : ∀ x : V, energyTail (L/7) x ≤ 4 * energyTail (L/42) (z.1 + √z.2 • x)) :
    ENNReal.ofReal (total n f z) * ENNReal.ofReal (tail (unitSlice n f z) (L/7)) ≤
      4 * jointT n (L/42) f z := by
  let g : Gas n → ℝ := fun x => energyTail (L/7) (x 0) * profile f z x
  let b : Gas n → ℝ := fun x =>
    energyTail (L/42) (affineTest z x 0) * profile f z x
  have hs : MeasurableSet {x : Gas n | L/7 < ‖x 0‖^2} :=
    measurableSet_lt measurable_const (by fun_prop)
  have htail : total n f z * tail (unitSlice n f z) (L/7) =
      ∫ x, g x ∂πN n := by
    unfold tail
    rw [← integral_indicator hs, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : L/7 < ‖x 0‖^2
    · simp [Set.indicator, hx, g, energyTail, unitSlice] <;>
        field_simp [hz.ne']
    · simp [Set.indicator, hx, g, energyTail]
  rw [← ENNReal.ofReal_mul hz.le, htail]
  by_cases hg : Integrable g (πN n)
  · have hgn : ∀ᵐ x ∂πN n, 0 ≤ g x := by
      filter_upwards [hp] with x hx
      dsimp only [g]
      refine mul_nonneg ?_ hx
      unfold energyTail
      split
      · exact sq_nonneg _
      · exact le_rfl
    rw [ofReal_integral_eq_lintegral_ofReal hg hgn]
    calc
      _ ≤ ∫⁻ x, (4 : ℝ≥0∞) * ENNReal.ofReal (b x) ∂πN n := by
        apply lintegral_mono_ae
        filter_upwards [hp] with x hx
        have hle : g x ≤ 4 * b x := by
          dsimp only [g, b]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (ht (x 0)) hx
        calc
          _ ≤ ENNReal.ofReal (4 * b x) := ENNReal.ofReal_le_ofReal hle
          _ = _ := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
            norm_num
      _ = 4 * jointT n (L/42) f z := by
        unfold jointT
        apply lintegral_const_mul'
        norm_num
  · rw [integral_undef hg, ENNReal.ofReal_zero]
    exact bot_le

end Landau
