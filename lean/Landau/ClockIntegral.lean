-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Transfer an almost everywhere lower bound to an endpoint inequality for an arbitrary clock. -/
theorem endpoints {h φ : ℝ → ℝ} {D : ℝ → ℝ≥0∞} {κ δ : ℝ}
    (hk : 0 < κ) (hd : 0 < δ)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ h s)
    (hm : AntitoneOn h (Ici 0))
    (hc : ContinuousOn φ (Ici 0))
    (hp : ∀ s : ℝ, 0 ≤ s → 0 < φ s)
    (law : ∀ a b : ℝ, 0 ≤ a → a < b →
      ENNReal.ofReal (h b) + (∫⁻ s in Ioc a b, D s) ≤ ENNReal.ofReal (h a))
    (low : ∀ᵐ s ∂volume, 0 ≤ s →
      ENNReal.ofReal (κ * φ s * h s ^ (1 + δ)) ≤ D s)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    h b + κ * ((∫ s in (0 : ℝ)..b, φ s) - ∫ s in (0 : ℝ)..a, φ s) *
      h b ^ (1 + δ) ≤ h a := by
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    simp
  have hb : 0 ≤ b := ha.trans hab
  have h0a : IntervalIntegrable φ volume 0 a := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha]
    exact hc.mono (fun s hs => mem_Ici.mpr hs.1)
  have hiab : IntervalIntegrable φ volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hc.mono (fun s hs => mem_Ici.mpr (ha.trans hs.1))
  have hφ : Integrable φ (volume.restrict (Ioc a b)) := hiab.1
  have hint : Integrable (fun s => κ * φ s * h b ^ (1 + δ))
      (volume.restrict (Ioc a b)) :=
    (hφ.const_mul κ).mul_const _
  have hnonneg : ∀ᵐ s ∂(volume.restrict (Ioc a b)),
      0 ≤ κ * φ s * h b ^ (1 + δ) := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards with s
    intro hs
    exact mul_nonneg (mul_nonneg hk.le (hp s (ha.trans hs.1.le)).le)
      (Real.rpow_nonneg (hn b hb) _)
  have hcomp :
      (∫⁻ s in Ioc a b, ENNReal.ofReal (κ * φ s * h b ^ (1 + δ))) ≤
        ∫⁻ s in Ioc a b, D s := by
    apply lintegral_mono_ae
    refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
    filter_upwards [low] with s hs
    intro hsab
    have hs0 : 0 ≤ s := ha.trans hsab.1.le
    have hbs : h b ≤ h s :=
      hm (mem_Ici.mpr hs0) (mem_Ici.mpr hb) hsab.2
    have hpow : h b ^ (1 + δ) ≤ h s ^ (1 + δ) :=
      Real.rpow_le_rpow (hn b hb) hbs (by linarith)
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hpow
        (mul_nonneg hk.le (hp s hs0).le))).trans (hs hs0)
  have hint0 : 0 ≤ ∫ s in Ioc a b, κ * φ s * h b ^ (1 + δ) :=
    integral_nonneg_of_ae hnonneg
  have hclock :
      κ * ((∫ s in (0 : ℝ)..b, φ s) - ∫ s in (0 : ℝ)..a, φ s) *
        h b ^ (1 + δ) =
      ∫ s in Ioc a b, κ * φ s * h b ^ (1 + δ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h0a hiab,
      add_sub_cancel_left, intervalIntegral.integral_of_le hab,
      MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul]
  rw [hclock]
  apply (ENNReal.ofReal_le_ofReal_iff (hn a ha)).mp
  rw [ENNReal.ofReal_add (hn b hb) hint0,
    ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  exact (add_le_add le_rfl hcomp).trans (law a b ha hlt)

end Landau
