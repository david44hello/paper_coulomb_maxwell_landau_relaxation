-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkovInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma slope_mass_eq {E : ℝ → ℝ} (hm : Antitone E)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    (∫⁻ s in Ioc 0 t, pastSlope E r s) =
      ENNReal.ofReal (((∫ s in (-r)..(t-r), E s) -
        (∫ s in (0:ℝ)..t, E s)) / r) := by
  have hi : IntervalIntegrable E volume 0 t := by
    apply hm.intervalIntegrable
  have ha : Antitone (fun s : ℝ => E (s - r)) := by
    intro a b hab
    exact hm (sub_le_sub hab le_rfl)
  have hj : IntervalIntegrable (fun s : ℝ => E (s - r)) volume 0 t := by
    apply ha.intervalIntegrable
  have hf : Integrable (fun s => (E (s-r) - E s) / r)
      (volume.restrict (Ioc 0 t)) := by
    exact (Integrable.sub hj.1 hi.1).div_const r
  have hn : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      0 ≤ (E (s-r) - E s) / r := by
    exact Filter.Eventually.of_forall fun s =>
      div_nonneg (sub_nonneg.mpr (hm (sub_le_self s hr.le))) hr.le
  unfold pastSlope
  rw [← ofReal_integral_eq_lintegral_ofReal hf hn]
  simp only [div_eq_mul_inv, integral_mul_const]
  rw [integral_sub hj.1 hi.1,
    ← intervalIntegral.integral_of_le ht.le,
    ← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_comp_sub_right, zero_sub]

private lemma slope_initial_interval {E : ℝ → ℝ}
    (h0 : ∀ s ≤ 0, E s = E 0) {r : ℝ} (hr : 0 < r) :
    (∫ s in (-r)..0, E s) = r * E 0 := by
  calc
    (∫ s in (-r)..0, E s) = ∫ _s in (-r)..0, E 0 := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [Set.uIcc_of_le (neg_nonpos.mpr hr.le)] at hs
      exact h0 s hs.2
    _ = r * E 0 := by
      simp [intervalIntegral.integral_const, smul_eq_mul]

private lemma slope_final_interval {E : ℝ → ℝ} (hm : Antitone E)
    {t r : ℝ} (hr : 0 < r) :
    r * E t ≤ ∫ s in (t-r)..t, E s := by
  have hi : IntervalIntegrable E volume (t-r) t := by
    apply hm.intervalIntegrable
  calc
    r * E t = ∫ _s in (t-r)..t, E t := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel]
    _ ≤ ∫ s in (t-r)..t, E s := by
      apply intervalIntegral.integral_mono_on (sub_le_self t hr.le)
        intervalIntegrable_const hi
      intro s hs
      exact hm hs.2

theorem slope_integral {E : ℝ → ℝ} (hm : Antitone E) (h0 : ∀ s ≤ 0, E s = E 0)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (hr' : r ≤ t) :
    (∫⁻ s in Ioc 0 t, pastSlope E r s) ≤ ENNReal.ofReal (E 0 - E t) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable E volume a b := by
    intro a b
    apply hm.intervalIntegrable
  have hleft := intervalIntegral.integral_add_adjacent_intervals
    (hi (-r) 0) (hi 0 (t-r))
  have hright := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (t-r)) (hi (t-r) t)
  have hinit := slope_initial_interval h0 hr
  have hfinal := slope_final_interval (t := t) hm hr
  rw [slope_mass_eq hm ht hr]
  apply ENNReal.ofReal_le_ofReal
  apply (div_le_iff₀ hr).2
  linarith only [hleft, hright, hinit, hfinal]

end Landau
