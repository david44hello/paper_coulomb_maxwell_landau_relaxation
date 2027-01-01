-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ShiftExtension
public import Landau.AverageRadial

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem shifted_profiles {k : ℝ} (hk : 1 < k) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 2 φ ∧
      (∀ r : ℝ, 0 ≤ r → deriv φ r = k*(1+r)^(k-1) ∧
        deriv (deriv φ) r = k*(k-1)*(1+r)^(k-2)) ∧
      (∀ r : ℝ, 0 ≤ r → φ r = (1+r)^k) ∧
      ∀ (n : ℕ) (F : Field n), Good F →
        pairing F (radial φ) = shifted F k ∧ MemLp (radial (n := n) φ) ⊤ (πN n) ∧
        ((0 : Field n) ≤ᵐ[πN n] radial φ) := by
  obtain ⟨φ, hφ, hformula⟩ := shifted_smooth hk
  have hc : Continuous φ := hφ.continuous
  refine ⟨φ, hφ, fun r hr => (hformula r hr).2,
    fun r hr => (hformula r hr).1, ?_⟩
  intro n F hg
  refine ⟨?_, ?_, ?_⟩
  · rw [pairing_radial hg hc]
    unfold shifted
    apply integral_congr_ae
    filter_upwards with x
    rw [(hformula (‖x 0‖ ^ 2) (sq_nonneg _)).1]
  · apply shell_bounded
    unfold radial
    fun_prop
  · filter_upwards with x
    change 0 ≤ radial φ x
    unfold radial
    apply div_nonneg
    · apply Finset.sum_nonneg
      intro i _
      rw [(hformula (‖x i‖ ^ 2) (sq_nonneg _)).1]
      exact Real.rpow_nonneg (add_nonneg zero_le_one (sq_nonneg _)) _
    · unfold Count
      positivity

end Landau
