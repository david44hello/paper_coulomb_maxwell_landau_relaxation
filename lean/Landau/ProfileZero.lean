-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem profile_zero {n : ℕ} {f : V → ℝ} {z : Parameters}
    (hp : ∀ᵐ x ∂πN n, 0 ≤ profile f z x) (hi : Integrable (profile f z) (πN n))
    (hz : ¬ 0 < total n f z) (A : Set (Gas n)) :
    (∫⁻ x in A, ENNReal.ofReal (profile f z x) ∂πN n) = 0 := by
  apply le_antisymm _ bot_le
  calc
    (∫⁻ x in A, ENNReal.ofReal (profile f z x) ∂πN n)
        ≤ ∫⁻ x in Set.univ, ENNReal.ofReal (profile f z x) ∂πN n :=
      lintegral_mono_set (Set.subset_univ A)
    _ = ∫⁻ x, ENNReal.ofReal (profile f z x) ∂πN n := by
      rw [Measure.restrict_univ]
    _ = ENNReal.ofReal (∫ x, profile f z x ∂πN n) :=
      (ofReal_integral_eq_lintegral_ofReal hi hp).symm
    _ = 0 := ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hz)

end Landau
