-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkovInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem keep_floor {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} (hs : Generated Q S)
    {F : Field n} (hf : Density (πN n) F) (ha : awayZero F) {t : ℝ} (ht : 0 ≤ t) :
    awayZero (S t F) := by
  obtain ⟨a, ha, hfloor⟩ := ha
  refine ⟨a, ha, ?_⟩
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  let u : Field n := fun _ => 1
  have hu : Integrable u (πN n) := integrable_const (1 : ℝ)
  have hF : Integrable F (πN n) := density_integrable hf
  have hc : Integrable ((-a) • u) (πN n) := by
    change Integrable (fun _ : Gas n => (-a) * 1) (πN n)
    exact integrable_const _
  have hn : (0 : Field n) ≤ᵐ[πN n] F + (-a) • u := by
    filter_upwards [hfloor] with x hx
    change 0 ≤ F x + (-a) * 1
    rw [mul_one, ← sub_eq_add_neg]
    exact sub_nonneg.mpr hx
  have hp := hs.positive t ht (F + (-a) • u) (hF.add hc) hn
  have hadd := hs.add t ht F ((-a) • u) hF hc
  have hscale := hs.scale t ht (-a) u hu
  have hone := hs.one t ht
  filter_upwards [hp, hadd, hscale, hone] with x hpx hax hsx hox
  change 0 ≤ S t (F + (-a) • u) x at hpx
  change S t (F + (-a) • u) x = S t F x + S t ((-a) • u) x at hax
  change S t ((-a) • u) x = (-a) * S t u x at hsx
  change S t u x = 1 at hox
  rw [hax, hsx, hox, mul_one, ← sub_eq_add_neg] at hpx
  exact sub_nonneg.mp hpx

end Landau
