-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SquareFields
public import Landau.Pairing

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace GeneratorLimit

variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S U : Flow n} {f g G : Field n} {t s h η : ℝ}

theorem short_interval (hu : Generated Q S) (hg : MemLp g 2 (πN n)) (he : 0 < η) :
    ∃ T : ℝ, 0 < T ∧ ∀ s : ℝ, 0 ≤ s → s ≤ T →
      eLpNorm (S s g - g) 2 (πN n) ≤ ENNReal.ofReal η := by
  have hsmall :
      {s : ℝ | eLpNorm (S s g - g) 2 (πN n) < ENNReal.ofReal η} ∈
        𝓝[>] (0 : ℝ) :=
    (hu.strong g hg) (Iio_mem_nhds (ENNReal.ofReal_pos.mpr he))
  obtain ⟨T, hT, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsmall
  refine ⟨T, hT, ?_⟩
  intro s hs hsT
  rcases hs.eq_or_lt with hzero | hpos
  · subst s
    simp [hu.start]
  · have hbound : eLpNorm (S s g - g) 2 (πN n) < ENNReal.ofReal η :=
      hsub (show s ∈ Ioc (0 : ℝ) T from ⟨hpos, hsT⟩)
    exact hbound.le

end GeneratorLimit

end Landau
