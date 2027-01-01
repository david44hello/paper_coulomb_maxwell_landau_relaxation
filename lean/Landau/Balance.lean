-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Balance

variable {H : ℝ → ℝ} {D : ℝ → ℝ≥0∞}

theorem anti (h : Balance H D) : AntitoneOn H (Ici 0) := by
  intro a ha b _ hab
  rcases hab.eq_or_lt with rfl | hlt
  · exact le_rfl
  apply (ENNReal.ofReal_le_ofReal_iff (h.nonneg a ha)).mp
  exact le_trans le_self_add (h.interval a b ha hlt)

/-- A nontrivial test with nonzero dissipation and a jump to equilibrium at time one. -/
theorem jump_example :
    Balance (fun t => if t < 1 then 2-t else 0)
      (fun t => if t < 1 then 1 else 0) := by
  constructor
  · intro t ht
    split <;> linarith
  intro a b ha hab
  by_cases hb : b < 1
  · rw [ite_eq_left hb, ite_eq_left (hab.trans hb)]
    have he : (∫⁻ t in Ioc a b, if t < 1 then (1 : ℝ≥0∞) else 0) =
        ENNReal.ofReal (b-a) := by
      rw [← Real.volume_Ioc, ← setLIntegral_one]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact ite_eq_left (lt_of_le_of_lt hx.2 hb)
    rw [he, ← ENNReal.ofReal_add (by linarith) (by linarith), sub_add_sub_cancel]
  rw [ite_eq_right hb, ENNReal.ofReal_zero, zero_add]
  by_cases h₁ : a < 1
  · rw [ite_eq_left h₁]
    calc
      _ ≤ ∫⁻ t in Ioc a b, (Ioc a (1:ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) t := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        split_ifs with h
        · rw [Set.indicator_of_mem (show t ∈ Ioc a (1:ℝ) from ⟨ht.1,h.le⟩)]
        · exact bot_le
      _ ≤ ∫⁻ t : ℝ, (Ioc a (1:ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) t := by
        exact lintegral_mono' Measure.restrict_le_self le_rfl
      _ ≤ _ := by
        rw [lintegral_indicator measurableSet_Ioc, setLIntegral_one, Real.volume_Ioc]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  · rw [ite_eq_right h₁, ENNReal.ofReal_zero]
    apply le_of_eq
    symm
    apply Eq.trans (lintegral_zero (μ := volume.restrict (Ioc a b))).symm
    symm
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact ite_eq_right (not_lt_of_ge ((le_of_not_gt h₁).trans hx.1.le))

end Balance

end Landau
