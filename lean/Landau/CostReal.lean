-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem cost_real_bound {p : ℝ≥0∞} {r a c d t u : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (h : ENNReal.ofReal r * p ≤
        (ENNReal.ofReal a * 4) * ENNReal.ofReal d + (ENNReal.ofReal c * 4) * ENNReal.ofReal t +
        ENNReal.ofReal u) :
    r * p.toReal ≤ 4*a*d + 4*c*t + u := by
  have hA : (ENNReal.ofReal a * 4) * ENNReal.ofReal d ≠ ⊤ := by
    finiteness
  have hB : (ENNReal.ofReal c * 4) * ENNReal.ofReal t ≠ ⊤ := by
    finiteness
  have hAB := ENNReal.add_ne_top.mpr ⟨hA, hB⟩
  have h' := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add hAB ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hA hB] at h'
  have h4 : (4 : ℝ≥0∞).toReal = 4 := by norm_num
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hc,
    ENNReal.toReal_ofReal hd, ENNReal.toReal_ofReal ht,
    ENNReal.toReal_ofReal hu, h4] at h'
  exact h'.trans_eq (by ring)

end Landau
