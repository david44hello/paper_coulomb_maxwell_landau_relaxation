-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathBasic
public import Landau.BathLogFormula
public import Landau.BathEntropyLimit
public import Landau.BathLimit

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

theorem component_H (hs : 0 < s) (hp : 0 < p) :
    let g := fun v => p * gas s v * log (p * gas s v / maxwellian v)
    Integrable g volume ∧ (∫ v, g v) = thermal s p := by
  obtain ⟨_,_,hi,hm,hi2,h2⟩ := gas_data hs
  let A := p * (log p - 3 * log s)
  let B := p * ((1 - (s^2)⁻¹)/2)
  have hpoint (v : V) : p * gas s v * log (p * gas s v / maxwellian v) =
      A * gas s v + B * (‖v‖^2 * gas s v) := by
    rw [log_gas hs hp]
    unfold A B
    ring
  dsimp only
  simp_rw [hpoint]
  refine ⟨(hi.const_mul A).add (hi2.const_mul B),?_⟩
  rw [integral_add (hi.const_mul A) (hi2.const_mul B), integral_const_mul,
    integral_const_mul, hm, h2]
  unfold thermal A B
  field_simp

theorem relative_lower (hr : 2 ≤ R) (hn : Normalized (sample R)) :
    thermal (1/2) (1-fraction R) + thermal R (fraction R) ≤ relativeH (sample R) := by
  obtain ⟨_,hc,hw,_,_⟩ := sample_bounds hr
  obtain ⟨hp,hp',_⟩ := fraction_bounds hr
  obtain ⟨hic,hec⟩ := component_H (by norm_num : (0:ℝ) < 1/2) (sub_pos.mpr hp')
  obtain ⟨hiw,hew⟩ := component_H (show 0 < R by linarith) hp
  rw [← hec,← hew,← integral_add hic hiw]
  apply integral_mono (hic.add hiw) hn.finite
  intro v
  have hm : 0 < maxwellian v := by unfold maxwellian; positivity
  have hl {a : ℝ} (ha : 0 < a) (h : a ≤ sample R v) :
      a * log (a / maxwellian v) ≤ a * log (sample R v / maxwellian v) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos ha hm)
      (div_le_div_of_nonneg_right h hm.le)) ha.le
  have h := add_le_add (hl (hc v) (le_add_of_nonneg_right (hw v).le))
    (hl (hw v) (le_add_of_nonneg_left (hc v).le))
  rw [← add_mul] at h
  exact h

theorem entropy_floor : ∀ᶠ R : ℝ in atTop, Normalized (sample R) →
    1/4 ≤ relativeH (sample R) := by
  filter_upwards [fraction_limit.eventually thermal_lower,eventually_ge_atTop (2:ℝ)]
    with R he hr
  exact fun hn => (he R hr).trans (relative_lower hr hn)

end Bath

end Landau
