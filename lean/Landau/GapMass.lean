-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GapTail
public import Landau.HardyField

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

def nearLine (n : ℕ) := {v : Gas n | collinearity v < 1/100}

theorem nearLine_meas (n : ℕ) : MeasurableSet (nearLine n) :=
  measurableSet_lt (measurable_collinearity n) measurable_const

theorem near_mass {n : ℕ} {χ : ℝ → ℝ} (hc : Cutoff (1/100) χ)
    (f : Field n) :
    (∫⁻ v in nearLine n, ENNReal.ofReal (f v ^ 2) ∂πN n) ≤
      ENNReal.ofReal (1/100) * singularMass f χ := by
  unfold singularMass
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := nearLine n)) le_rfl)
  apply lintegral_mono_ae
  have h : ∀ᵐ v ∂(πN n).restrict (nearLine n), v ∈ shell n :=
    ae_restrict_of_ae (gas_shell n)
  filter_upwards [ae_restrict_mem (nearLine_meas n),h] with v hv hs
  have hv' : collinearity v < 1/100 := hv
  have hcut := hc.2.2.2.2.1 _ ⟨(collinear_bounds hs).1,hv'.le⟩
  rw [hcut, one_mul]
  calc
    _ = ENNReal.ofReal (1/100) * (ENNReal.ofReal (f v ^ 2) / ENNReal.ofReal (1/100)) := by
      rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<1/100),
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/100)]
      congr 1
      ring
    _ ≤ _ := by
      simp only [div_eq_mul_inv]
      exact mul_le_mul_right (mul_le_mul_right
        (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hv'.le)) _) _

theorem near_variance (hh : Hardy) {χ : ℝ → ℝ} (hc : Cutoff (1/100) χ)
    {n : ℕ} (hn : 4 ≤ n) {f : Field n} (hf : ContDiff ℝ ∞ f) :
    (∫⁻ x in nearLine n, ENNReal.ofReal ((f x - ∫ y, f y ∂πN n)^2) ∂πN n) ≤
      ENNReal.ofReal ((36 * realEnergy f + 96 * variance (πN n) f) / (100 * Count n)) := by
  let g := fun x => f x - ∫ y, f y ∂πN n
  have hg : ContDiff ℝ ∞ g := hf.sub contDiff_const
  have hp : 0 < Count n := by unfold Count; positivity
  have hv : 0 ≤ variance (πN n) f := integral_nonneg fun _ => sq_nonneg _
  have he := energy_nonneg f
  have hb := hh _ χ hc n (by omega) g hg
  unfold g at hb
  rw [reduced_translate, reduced_integral hf] at hb
  refine (near_mass hc g).trans ((mul_le_mul_right hb _).trans ?_)
  have hband : (∫⁻ x in {v : Gas n | collinearity v ∈ Icc (1/100) (1/10)},
      ENNReal.ofReal ((f x - ∫ y, f y ∂πN n)^2) ∂πN n) ≤
      ENNReal.ofReal (variance (πN n) f) := by
    rw [variance_integral hf.continuous]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  refine (mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right hband _)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  ring

end Landau
