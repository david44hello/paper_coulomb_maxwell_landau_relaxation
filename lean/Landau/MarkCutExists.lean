-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkLabels
public import Landau.HardyMass

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private theorem markTransition_smooth :
    ContDiff ℝ ∞ smoothTransition := by
  apply smoothTransition.contDiff

private theorem markTransition_bounds (t : ℝ) :
    smoothTransition t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · apply smoothTransition.nonneg
  · apply smoothTransition.le_one

private def markPrimitive (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, smoothTransition t

private theorem markPrimitive_deriv (x : ℝ) :
    HasDerivAt markPrimitive (smoothTransition x) x := by
  have hc := markTransition_smooth.continuous
  unfold markPrimitive
  apply intervalIntegral.integral_hasDerivAt_right
  · exact hc.intervalIntegrable _ _
  · apply hc.stronglyMeasurableAtFilter
  · exact hc.continuousAt

private theorem markPrimitive_smooth :
    ContDiff ℝ ∞ markPrimitive := by
  have hd : Differentiable ℝ markPrimitive :=
    fun x => (markPrimitive_deriv x).differentiableAt
  have he : deriv markPrimitive = smoothTransition :=
    funext fun x => (markPrimitive_deriv x).deriv
  have hc : ContDiff ℝ ∞ (deriv markPrimitive) := by
    rw [he]
    exact markTransition_smooth
  first
  | exact contDiff_infty_iff_deriv.mpr ⟨hd, hc⟩
  | have hs : ContDiff ℝ (∞ + 1) markPrimitive := by
      rw [contDiff_succ_iff_deriv]
      all_goals first | exact ⟨hd, hc⟩ | simp
    simpa using hs

private def markStep (x : ℝ) : ℝ :=
  markPrimitive (2 * x) - markPrimitive (2 * x - 1)

private theorem markStep_smooth :
    ContDiff ℝ ∞ markStep := by
  have h₁ : ContDiff ℝ ∞ (fun x : ℝ => 2 * x) := by
    fun_prop
  have h₂ : ContDiff ℝ ∞ (fun x : ℝ => 2 * x - 1) := by
    fun_prop
  exact (markPrimitive_smooth.comp h₁).sub
    (markPrimitive_smooth.comp h₂)

private theorem markStep_integral (x : ℝ) :
    markStep x = ∫ t in (2 * x - 1)..(2 * x), smoothTransition t := by
  have hi (a b : ℝ) : IntervalIntegrable smoothTransition volume a b :=
    markTransition_smooth.continuous.intervalIntegrable a b
  unfold markStep markPrimitive
  rw [sub_eq_iff_eq_add, add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (2 * x - 1)) (hi (2 * x - 1) (2 * x))).symm

private theorem markStep_compare (x a b : ℝ)
    (h : ∀ t ∈ Icc (2 * x - 1) (2 * x),
      smoothTransition t ∈ Icc a b) :
    markStep x ∈ Icc a b := by
  have hle : 2 * x - 1 ≤ 2 * x := by linarith
  have hi : IntervalIntegrable smoothTransition volume (2 * x - 1) (2 * x) :=
    markTransition_smooth.continuous.intervalIntegrable _ _
  have hci (c : ℝ) :
      IntervalIntegrable (fun _ : ℝ => c) volume (2 * x - 1) (2 * x) :=
    continuous_const.intervalIntegrable _ _
  have hconst (c : ℝ) :
      (∫ _t in (2 * x - 1)..(2 * x), c) = c := by
    rw [intervalIntegral.integral_const, sub_sub_cancel, one_smul]
  rw [markStep_integral]
  constructor
  · calc
      a = ∫ _t in (2 * x - 1)..(2 * x), a := (hconst a).symm
      _ ≤ ∫ t in (2 * x - 1)..(2 * x), smoothTransition t :=
        intervalIntegral.integral_mono_on hle (hci a) hi
          (fun t ht => (h t ht).1)
  · calc
      (∫ t in (2 * x - 1)..(2 * x), smoothTransition t) ≤
          ∫ _t in (2 * x - 1)..(2 * x), b :=
        intervalIntegral.integral_mono_on hle hi (hci b)
          (fun t ht => (h t ht).2)
      _ = b := hconst b

private theorem markStep_bounds (x : ℝ) :
    markStep x ∈ Icc (0 : ℝ) 1 := by
  exact markStep_compare x 0 1 (fun t _ => markTransition_bounds t)

private theorem markStep_zero (x : ℝ) (hx : x ≤ 0) :
    markStep x = 0 := by
  have h := markStep_compare x 0 0 (by
    intro t ht
    have hz : smoothTransition t = 0 := by
      apply smoothTransition.zero_of_nonpos
      linarith [ht.2]
    rw [hz]
    exact ⟨le_rfl, le_rfl⟩)
  exact le_antisymm h.2 h.1

private theorem markStep_one (x : ℝ) (hx : 1 ≤ x) :
    markStep x = 1 := by
  have h := markStep_compare x 1 1 (by
    intro t ht
    have ho : smoothTransition t = 1 := by
      apply smoothTransition.one_of_one_le
      linarith [ht.1]
    rw [ho]
    exact ⟨le_rfl, le_rfl⟩)
  exact le_antisymm h.2 h.1

private theorem markStep_deriv (x : ℝ) :
    HasDerivAt markStep
      (smoothTransition (2 * x) * 2 - smoothTransition (2 * x - 1) * 2) x := by
  let f : ℝ → ℝ := fun t => 2 * t
  let g : ℝ → ℝ := fun t => 2 * t - 1
  have hf : HasDerivAt f 2 x := by
    simpa only [f, mul_one] using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have hg : HasDerivAt g 2 x := hf.sub_const 1
  have hf' := (markPrimitive_deriv (f x)).comp x hf
  have hg' := (markPrimitive_deriv (g x)).comp x hg
  exact hf'.sub hg'

private theorem markStep_slope (x : ℝ) :
    |deriv markStep x| ≤ 2 := by
  rw [(markStep_deriv x).deriv]
  obtain ⟨ha, hb⟩ := markTransition_bounds (2 * x)
  obtain ⟨hc, hd⟩ := markTransition_bounds (2 * x - 1)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem mark_cut_exists {L : ℝ} (hL : 0 < L) : ∃ ψ : ℝ → ℝ, MarkCut L ψ := by
  let u : ℝ → ℝ := fun s => (s - L) / L
  have hu : ContDiff ℝ ∞ u := by
    unfold u
    simp only [div_eq_mul_inv]
    fun_prop
  refine ⟨fun s => 1 - markStep (u s), ?_⟩
  constructor
  · exact contDiff_const.sub (markStep_smooth.comp hu)
  · intro s
    obtain ⟨h₀, h₁⟩ := markStep_bounds (u s)
    exact ⟨sub_nonneg.mpr h₁, sub_le_self _ h₀⟩
  · intro s hs
    have h : u s ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hL.le
    change 1 - markStep (u s) = 1
    rw [markStep_zero _ h, sub_zero]
  · intro s hs
    have h : 1 ≤ u s := by
      change 1 ≤ (s - L) / L
      apply (le_div_iff₀ hL).mpr
      linarith
    change 1 - markStep (u s) = 0
    rw [markStep_one _ h, sub_self]
  · intro s
    have hdu : HasDerivAt u (1 / L) s :=
      ((hasDerivAt_id' s).sub_const L).div_const L
    have hdm : HasDerivAt markStep (deriv markStep (u s)) (u s) :=
      (markStep_deriv (u s)).differentiableAt.hasDerivAt
    have hdψ : HasDerivAt (fun t : ℝ => 1 - markStep (u t))
        (0 - deriv markStep (u s) * (1 / L)) s :=
      (hasDerivAt_const s (1 : ℝ)).sub (hdm.comp s hdu)
    rw [hdψ.deriv, zero_sub, abs_neg, ← mul_div_assoc, mul_one,
      abs_div, abs_of_pos hL]
    exact div_le_div_of_nonneg_right (markStep_slope (u s)) hL.le

end Landau
