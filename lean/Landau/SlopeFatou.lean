-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkovInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma pastSlope_measurable {E : ℝ → ℝ} (hm : Antitone E) (r : ℝ) :
    Measurable (pastSlope E r) := by
  have hs : Measurable (fun s : ℝ => s - r) :=
    measurable_id.sub measurable_const
  have hd : Measurable (fun s : ℝ => (E (s - r) - E s) / r) :=
    ((hm.measurable.comp hs).sub hm.measurable).div_const r
  exact hd.ennreal_ofReal

private lemma slope_liminf_sequence (f : ℝ → ℝ≥0∞) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝[>] (0 : ℝ))) :
    liminf f (𝓝[>] (0 : ℝ)) ≤ liminf (fun k => f (r k)) atTop := by
  change sSup {a : ℝ≥0∞ | ∀ᶠ x in 𝓝[>] (0 : ℝ), a ≤ f x} ≤
    sSup {a : ℝ≥0∞ | ∀ᶠ k in atTop, a ≤ f (r k)}
  apply sSup_le_sSup
  intro a ha
  change ∀ᶠ x in 𝓝[>] (0 : ℝ), a ≤ f x at ha
  change ∀ᶠ k in atTop, a ≤ f (r k)
  exact hr.eventually ha

theorem slope_fatou {E : ℝ → ℝ} (hm : Antitone E) {t : ℝ} (ht : 0 < t)
    {D : ℝ → ℝ≥0∞}
    (hstep : ∀ r : ℝ, 0 < r → r ≤ t →
      (∫⁻ s in Ioc 0 t, pastSlope E r s) ≤ ENNReal.ofReal (E 0 - E t))
    (hlower : ∀ s, 0 < s →
      D s ≤ liminf (fun r => pastSlope E r s) (𝓝[>] (0:ℝ))) :
    (∫⁻ s in Ioc 0 t, D s) ≤ ENNReal.ofReal (E 0 - E t) := by
  let r : ℕ → ℝ := fun k => t * level k
  have hrpos : ∀ k, 0 < r k := by
    intro k
    exact mul_pos ht (level_range k).1
  have hrle : ∀ k, r k ≤ t := by
    intro k
    exact mul_le_of_le_one_right ht.le (level_range k).2
  have hr : Tendsto r atTop (𝓝[>] (0 : ℝ)) := by
    have hzero : Tendsto level atTop (𝓝 (0 : ℝ)) :=
      level_tendsto.mono_right nhdsWithin_le_nhds
    have hc : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) :=
      tendsto_const_nhds
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [r, mul_zero] using hc.mul hzero
    · exact Eventually.of_forall hrpos
  have hmeas : ∀ k, Measurable (pastSlope E (r k)) :=
    fun k => pastSlope_measurable hm (r k)
  have hprod : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      D s ≤ liminf (fun k => pastSlope E (r k) s) atTop := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (hlower s hs.1).trans
      (slope_liminf_sequence (fun u => pastSlope E u s) hr)
  let H : ℝ → ℝ≥0∞ := fun s =>
    if s = 0 then ENNReal.ofReal (E 0 - E t) else 0
  have hH0 : H 0 = ENNReal.ofReal (E 0 - E t) := by
    simp [H]
  have hHt : H t = 0 := by
    simp [H, ht.ne']
  have hpass : H t + (∫⁻ s in Ioc 0 t, D s) ≤ H 0 := by
    refine pass_entropy (H := fun _ => H)
      (D := fun k => pastSlope E (r k)) (G := H) (E := D)
      (s := 0) (t := t) ?_ hmeas tendsto_const_nhds ?_ hprod
    · intro k
      simpa only [hHt, zero_add, hH0] using
        hstep (r k) (hrpos k) (hrle k)
    · rw [hHt]
      exact bot_le
  simpa only [hHt, zero_add, hH0] using hpass

end Landau
