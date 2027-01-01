-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.WindowArea
public import Landau.WindowRestore
public import Landau.WindowScale
public import Landau.WindowBorel
public import Landau.NLNormalize

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem window_scarce (hn : NormalCoordinates) {n : ℕ} {K δ r s L : ℝ} {a : V → ℝ}
    (hk : 0 < K) (ha : ∀ u v : V, |a u - a v| ≤ K*‖u-v‖)
    (hm : Measurable a) (hd : δ ≤ 1/4) (hr : r+3*K*δ ≤ s)
    (hw : 1/2 ≤ (statsLaw n maxwellian).real (tempWindow δ))
    (h : exp (Count n * r) * (sampleLaw n maxwellian).real (testSet n a r) ≤ 1) :
    scarce (goodTest n a s L) r := by
  letI : IsProbabilityMeasure (lawV maxwellian) :=
    law_probability nontrivial_gaussian.1
  letI : IsProbabilityMeasure (sampleLaw n maxwellian) := by
    unfold sampleLaw
    infer_instance
  have hsub : eventAt n δ (goodTest n a s L) ⊆ testSet n a r := by
    intro v hv
    have hz : sampleStats v ∈ tempWindow δ := hv.1
    have hs : s ≤ empirical a (gasRadial v) := hv.2.1
    obtain ⟨hx, heq⟩ := restore_window hd hz
    have hb := window_scale hk ha hz hd hx
    rw [heq] at hb
    change r ≤ empirical a v
    linarith only [hr, hs, (abs_le.mp hb).1]
  have hgood : MeasurableSet (goodTest n a s L) :=
    (window_meas (n := n) hm s L δ).2.2.1
  have hmono :
      (sampleLaw n maxwellian).real (eventAt n δ (goodTest n a s L)) ≤
        (sampleLaw n maxwellian).real (testSet n a r) := by
    exact ENNReal.toReal_mono
      (measure_ne_top (sampleLaw n maxwellian) (testSet n a r))
      (measure_mono hsub)
  have hbound :=
    (mul_le_mul_of_nonneg_left hmono (exp_pos (Count n * r)).le).trans h
  rw [window_area hn δ hgood] at hbound
  have harea : 0 ≤ (πN n).real (goodTest n a s L) :=
    ENNReal.toReal_nonneg
  have hhalf := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw harea) (exp_pos (Count n * r)).le
  unfold scarce
  linarith only [hhalf.trans hbound]

end Landau
