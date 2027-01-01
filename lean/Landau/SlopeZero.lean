-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FormSlope

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace FormSlope
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u : Field n} {t : ℝ}

theorem zero_continuous (hs : Generated Q S) (hf : MemLp f 2 (πN n))
    (hu : MemLp u 2 (πN n))
    (bound : ∀ t, 0 ≤ t → |scalar S f u t - pairing f u| ≤ tnorm (S t f - f) * tnorm u) :
    ContinuousWithinAt (scalar S f u) (Ici 0) 0 := by
  have hnorm : Tendsto (fun t => tnorm (S t f - f))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [tnorm, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hs.strong f hf)
  have hmul : Tendsto (fun t => tnorm (S t f - f) * tnorm u)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using hnorm.mul_const (tnorm u)
  have hzero : scalar S f u 0 = pairing f u := by
    simp only [scalar, hs.start]
  unfold ContinuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), tnorm (S t f - f) * tnorm u < ε :=
    hmul.eventually (Iio_mem_nhds hε)
  rw [eventually_nhdsWithin_iff] at he ⊢
  filter_upwards [he] with t ht
  intro ht0
  rcases (show 0 ≤ t from ht0).eq_or_lt with h | h
  · subst t
    simpa only [dist_self] using hε
  · rw [Real.dist_eq, hzero]
    exact lt_of_le_of_lt (bound t h.le) (ht h)

end FormSlope

end Landau
