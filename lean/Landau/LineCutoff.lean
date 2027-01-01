-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GeometricGoals

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

/-- Smooth unit-height plateau on [13/1000,97/1000]. Its integral is at
least 84/1000, so normalization costs less than 12 in the derivative. -/
private def ramp (x : ℝ) : ℝ :=
  smoothTransition ((x-1/100)*(1000/3)) * smoothTransition ((1/10-x)*(1000/3))

private theorem ramp_smooth : ContDiff ℝ ∞ ramp := by
  have ht : ContDiff ℝ ∞ smoothTransition := Real.smoothTransition.contDiff
  exact (ht.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)).mul
    (ht.comp ((contDiff_const.sub contDiff_id).mul contDiff_const))

private theorem ramp_bounds (t : ℝ) : ramp t ∈ Icc (0:ℝ) 1 := by
  unfold ramp
  constructor
  · exact mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  · exact (mul_le_mul_of_nonneg_right (smoothTransition.le_one _)
      (smoothTransition.nonneg _)).trans (by rw [one_mul]; exact smoothTransition.le_one _)

private def primitive (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, ramp t

private theorem ramp_deriv (x : ℝ) : HasDerivAt primitive (ramp x) x := by
  have h := ramp_smooth.continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

private theorem ramp_total : 1/12 ≤ primitive 1 := by
  have he : (∫ t in (13/1000:ℝ)..(97/1000:ℝ), ramp t) =
      ∫ _ in (13/1000:ℝ)..(97/1000:ℝ), (1:ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) ?_
    intro t ht
    unfold ramp
    rw [smoothTransition.one_of_one_le (by linarith [ht.1]),
      smoothTransition.one_of_one_le (by linarith [ht.2]),one_mul]
  refine le_trans ?_ (intervalIntegral.integral_mono_interval
    (by norm_num : (0:ℝ) ≤ 13/1000) (by norm_num : (13:ℝ)/1000 ≤ 97/1000)
    (by norm_num : (97:ℝ)/1000 ≤ 1) (Eventually.of_forall fun t => (ramp_bounds t).1)
    (ramp_smooth.continuous.intervalIntegrable 0 1))
  rw [he, intervalIntegral.integral_const, smul_eq_mul]
  norm_num

theorem line_cutoff : ∃ χ : ℝ → ℝ, Cutoff (1/100) χ := by
  have hs : ContDiff ℝ ∞ primitive := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (ramp_deriv x).differentiableAt, ?_⟩
    rw [show deriv primitive = ramp by funext x; exact (ramp_deriv x).deriv]
    exact ramp_smooth
  have hpos : 0 < primitive 1 := by linarith [ramp_total]
  have hi (a b : ℝ) : IntervalIntegrable ramp volume a b :=
    ramp_smooth.continuous.intervalIntegrable a b
  refine ⟨fun x => 1 - primitive x / primitive 1,by norm_num,by norm_num,
    contDiff_const.sub (hs.div_const _),?_,?_,?_⟩
  · intro x hx
    have h0 : 0 ≤ primitive x :=
      intervalIntegral.integral_nonneg hx.1 fun t _ => (ramp_bounds t).1
    have h1 : primitive x ≤ primitive 1 := intervalIntegral.integral_mono_interval
      le_rfl hx.1 hx.2 (Eventually.of_forall fun t => (ramp_bounds t).1) (hi 0 1)
    constructor
    · exact ⟨sub_nonneg.mpr ((div_le_one hpos).mpr h1),
        sub_le_self _ (div_nonneg h0 hpos.le)⟩
    · rw [(((ramp_deriv x).div_const (primitive 1)).const_sub 1).deriv]
      have hh : ramp x / primitive 1 ≤ 12 := by
        rw [div_le_iff₀ hpos]
        linarith [(ramp_bounds x).2, ramp_total]
      exact ⟨neg_le_neg hh,neg_nonpos.mpr (div_nonneg (ramp_bounds x).1 hpos.le)⟩
  · intro x hx
    have hz : primitive x = 0 := by
      have h : (∫ t in (0:ℝ)..x, ramp t) = ∫ _ in (0:ℝ)..x, (0:ℝ) := by
        refine intervalIntegral.integral_congr_Ioo_of_le hx.1 ?_
        intro t ht
        unfold ramp
        rw [smoothTransition.zero_of_nonpos (by linarith [ht.2,hx.2]),zero_mul]
      simpa [primitive] using h
    simp [hz]
  · intro x hx
    have hz : (∫ t in x..(1:ℝ), ramp t) = ∫ _ in x..(1:ℝ), (0:ℝ) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hx.2 ?_
      intro t ht
      unfold ramp
      rw [smoothTransition.zero_of_nonpos (x := (1/10-t)*(1000/3))
        (by linarith [ht.1,hx.1]),mul_zero]
    have h : primitive x = primitive 1 := by
      have h' := intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x 1)
      rw [hz] at h'
      simpa [primitive] using h'
    change 1 - primitive x / primitive 1 = 0
    rw [h,div_self hpos.ne',sub_self]

end Landau
