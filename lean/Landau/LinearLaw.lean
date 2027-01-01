-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.TimeGrid

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem linear_law {h : ℝ → ℝ} {D : ℝ → ℝ≥0∞} {c t : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hn : ∀ s : ℝ, 0 ≤ s → 0 ≤ h s)
    (hm : AntitoneOn h (Ici 0))
    (law : ∀ a b : ℝ, 0 ≤ a → a < b →
      ENNReal.ofReal (h b) + (∫⁻ s in Ioc a b, D s) ≤ ENNReal.ofReal (h a))
    (low : ∀ᵐ s ∂volume, 0 ≤ s → s ≤ t → ENNReal.ofReal (c * h s) ≤ D s) :
    h t ≤ exp (-(c * t)) * h 0 := by
  apply grid_bound hc ht
  intro a b ha hab hbt
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have hb : 0 ≤ b := ha.trans hab
  have hmono :
      (∫⁻ _s in Ioc a b, ENNReal.ofReal (c * h b)) ≤
        ∫⁻ s in Ioc a b, D s := by
    apply lintegral_mono_ae
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [low] with s hs
    intro hmem
    have hs0 : 0 ≤ s := ha.trans hmem.1.le
    have hbs : h b ≤ h s := hm hs0 hb hmem.2
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left hbs hc)).trans
        (hs hs0 (hmem.2.trans hbt))
  rw [setLIntegral_const, Real.volume_Ioc] at hmono
  have hstep := (add_le_add (le_refl (ENNReal.ofReal (h b))) hmono).trans
    (law a b ha hab')
  have hcb : 0 ≤ c * h b := mul_nonneg hc (hn b hb)
  rw [← ENNReal.ofReal_mul hcb,
      ← ENNReal.ofReal_add (hn b hb) (mul_nonneg hcb (sub_nonneg.mpr hab)),
      ENNReal.ofReal_le_ofReal_iff (hn a ha)] at hstep
  rw [show (b - a) * c * h b = c * h b * (b - a) by ring]
  exact hstep

end Landau
