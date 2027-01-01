-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockTest

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem energy_tail_mean {f : V → ℝ} (hf : Normalized f) (L : ℝ) :
    Integrable (energyTail L) (lawV f) ∧ (∫ v, energyTail L v ∂lawV f) = nlTail f L := by
  have hchange (g : V → ℝ) :
      (∫ v, g v ∂lawV f) = ∫ v, g v * f v := by
    calc
      _ = ∫ v, (ENNReal.ofReal (f v)).toReal • g v := by
        unfold lawV
        apply integral_withDensity_eq_integral_toReal_smul
        · exact hf.density.meas.ennreal_ofReal
        · filter_upwards [] with v
          simp
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hf.density.nonneg] with v hv
        rw [ENNReal.toReal_ofReal hv, smul_eq_mul, mul_comm]
  have hE : Integrable (fun v : V => ‖v‖ ^ 2) (lawV f) := by
    have hval : (∫ v, ‖v‖ ^ 2 ∂lawV f) = 3 :=
      (hchange (fun v : V => ‖v‖ ^ 2)).trans hf.energy
    by_contra h
    rw [integral_undef h] at hval
    norm_num at hval
  let s := {v : V | L < ‖v‖ ^ 2}
  have hs : MeasurableSet s := by
    unfold s
    apply measurableSet_lt
    · exact measurable_const
    · fun_prop
  have htail : energyTail L = s.indicator (fun v : V => ‖v‖ ^ 2) := by
    funext v
    by_cases hv : L < ‖v‖ ^ 2 <;> simp [energyTail, s, Set.indicator, hv]
  rw [htail]
  refine ⟨hE.indicator hs, ?_⟩
  rw [hchange]
  change (∫ v, s.indicator (fun x : V => ‖x‖ ^ 2) v * f v) =
    ∫ v in s, ‖v‖ ^ 2 * f v
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [] with v
  by_cases hv : v ∈ s <;> simp [Set.indicator, hv]

end Landau
