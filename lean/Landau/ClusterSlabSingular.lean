-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

private def singularUnitVolume : ℝ :=
  (volume (Metric.ball (0 : V) 1)).toReal

private lemma singularUnitVolume_nonneg : 0 ≤ singularUnitVolume :=
  ENNReal.toReal_nonneg

private lemma singular_ball_volume (z : V) {d : ℝ} (hd : 0 < d) :
    (volume : Measure V).real (Metric.ball z d) = d^3 * singularUnitVolume := by
  have hdim : Module.finrank ℝ V = 3 := by simp [V]
  change (volume (Metric.ball z d)).toReal =
    d^3 * (volume (Metric.ball (0 : V) 1)).toReal
  rw [Measure.addHaar_ball] <;>
    simp [hdim, hd, hd.le, ENNReal.toReal_mul, pow_nonneg hd.le,
      ENNReal.toReal_ofReal hd.le, ENNReal.toReal_ofReal (pow_nonneg hd.le 3),
      mul_comm]

private lemma singular_half_power (ha1 : α ≤ 1) {d : ℝ} (hd : 0 < d) :
    (d/2)^(-α) ≤ 2 * d^(-α) := by
  have htwo : (2 : ℝ)^α ≤ 2 := by
    calc
      _ ≤ (2 : ℝ)^(1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
      _ = 2 := Real.rpow_one _
  rw [Real.div_rpow hd.le (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right htwo (by positivity)

private lemma singular_le_half (ha : 0 < α) (ha1 : α ≤ 1) (he : 0 < ε)
    {d : ℝ} (hd : 0 < d) {v z : V}
    (h : (d/2)^2 ≤ ‖v-z‖^2 + ε) :
    singular α ε v z ≤ 2 * d^(-α) := by
  have hl : 0 < (d/2)^2 := by positivity
  have hr : 0 < ‖v-z‖^2 + ε := by positivity
  unfold singular
  calc
    (‖v-z‖^2 + ε)^(-α/2) ≤ ((d/2)^2)^(-α/2) := by
      rw [neg_div, Real.rpow_neg hr.le, Real.rpow_neg hl.le,
        inv_eq_one_div, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (Real.rpow_le_rpow hl.le h (by positivity))
    _ = (d/2)^(-α) := by
      rw [← Real.rpow_natCast (d/2) 2,
        ← Real.rpow_mul (by positivity : 0 ≤ d/2)]
      congr 1
      push_cast
      ring
    _ ≤ 2 * d^(-α) := singular_half_power ha1 hd

private lemma singular_ball_cut (z : V) {d : ℝ} (hd : 0 < d)
    (f : V → ℝ) (hf : IntegrableOn f (Metric.ball z d))
    {s : Set V} (hs : MeasurableSet s) (hsub : s ⊆ Metric.ball z d)
    (c : ℝ) (hc : 0 ≤ c) (hle : ∀ v ∉ s, f v ≤ c) :
    (∫ v in Metric.ball z d, f v) ≤
      (∫ v in s, f v) + d^3 * singularUnitVolume * c := by
  have hi : Integrable (s.indicator f) (volume.restrict (Metric.ball z d)) :=
    Integrable.indicator hf hs
  have hk : Integrable (fun _ : V => c) (volume.restrict (Metric.ball z d)) := by
    have hcont : ContinuousOn (fun _ : V => c) (Metric.closedBall z d) :=
      continuous_const.continuousOn
    exact (hcont.integrableOn_compact (isCompact_closedBall z d)).mono_set
      Metric.ball_subset_closedBall
  calc
    (∫ v in Metric.ball z d, f v) ≤
        ∫ v in Metric.ball z d, (s.indicator f v + c) := by
      refine integral_mono hf (hi.add hk) ?_
      intro v
      change f v ≤ s.indicator f v + c
      by_cases hv : v ∈ s
      · rw [Set.indicator_of_mem hv]
        exact le_add_of_nonneg_right hc
      · rw [Set.indicator_of_notMem hv, zero_add]
        exact hle v hv
    _ = (∫ v in s, f v) + d^3 * singularUnitVolume * c := by
      rw [integral_add hi hk, integral_indicator hs,
        Measure.restrict_restrict hs, inter_eq_self_of_subset_left hsub,
        setIntegral_const, smul_eq_mul, singular_ball_volume z hd]

private lemma singular_ball_aux (ha : 0 < α) (ha1 : α ≤ 1) (he : 0 < ε)
    (z : V) (j : ℕ) (d : ℝ) (hd : 0 < d)
    (hsize : d ≤ (2 : ℝ)^j * √ε)
    (hf : IntegrableOn (fun v => singular α ε v z) (Metric.ball z d)) :
    (∫ v in Metric.ball z d, singular α ε v z) ≤
      4 * singularUnitVolume * d^3 * d^(-α) := by
  have hu := singularUnitVolume_nonneg
  induction j generalizing d with
  | zero =>
    rw [pow_zero, one_mul] at hsize
    have hsmall : (d/2)^2 ≤ ε := by
      calc
        _ ≤ (√ε)^2 :=
          pow_le_pow_left₀ (by positivity) (by linarith : d/2 ≤ √ε) 2
        _ = ε := Real.sq_sqrt he.le
    have hpoint : ∀ v ∉ (∅ : Set V), singular α ε v z ≤ 2 * d^(-α) := by
      intro v _
      apply singular_le_half ha ha1 he hd
      exact hsmall.trans (le_add_of_nonneg_left (sq_nonneg _))
    have hcut := singular_ball_cut z hd (fun v => singular α ε v z) hf
      (s := ∅) MeasurableSet.empty (empty_subset _) (2 * d^(-α))
      (by positivity) hpoint
    rw [setIntegral_empty, zero_add] at hcut
    calc
      _ ≤ d^3 * singularUnitVolume * (2 * d^(-α)) := hcut
      _ ≤ d^3 * singularUnitVolume * (2 * d^(-α)) +
          d^3 * singularUnitVolume * (2 * d^(-α)) :=
        le_add_of_nonneg_right (by positivity)
      _ = _ := by ring
  | succ j ih =>
    have hd' : 0 < d/2 := by positivity
    have hsub : Metric.ball z (d/2) ⊆ Metric.ball z d :=
      Metric.ball_subset_ball (by linarith)
    have hsize' : d/2 ≤ (2 : ℝ)^j * √ε := by
      rw [pow_succ, mul_right_comm] at hsize
      linarith
    have hinner := ih (d/2) hd' hsize' (hf.mono_set hsub)
    have hpoint : ∀ v ∉ Metric.ball z (d/2),
        singular α ε v z ≤ 2 * d^(-α) := by
      intro v hv
      rw [Metric.mem_ball, dist_eq_norm] at hv
      have hv' : d/2 ≤ ‖v-z‖ := le_of_not_gt hv
      apply singular_le_half ha ha1 he hd
      exact (pow_le_pow_left₀ hd'.le hv' 2).trans (le_add_of_nonneg_right he.le)
    have hcut := singular_ball_cut z hd (fun v => singular α ε v z) hf
      (s := Metric.ball z (d/2)) measurableSet_ball hsub (2 * d^(-α))
      (by positivity) hpoint
    have hinner' :
        (∫ v in Metric.ball z (d/2), singular α ε v z) ≤
          4 * singularUnitVolume * (d/2)^3 * (2 * d^(-α)) :=
      hinner.trans (mul_le_mul_of_nonneg_left
        (singular_half_power ha1 hd) (by positivity))
    calc
      _ ≤ (∫ v in Metric.ball z (d/2), singular α ε v z) +
          d^3 * singularUnitVolume * (2 * d^(-α)) := hcut
      _ ≤ 4 * singularUnitVolume * (d/2)^3 * (2 * d^(-α)) +
          d^3 * singularUnitVolume * (2 * d^(-α)) :=
        add_le_add hinner' le_rfl
      _ = 3 * (singularUnitVolume * d^3 * d^(-α)) := by ring
      _ ≤ 4 * (singularUnitVolume * d^3 * d^(-α)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring

theorem ball_singular :
    ∃ C : ℝ, 0 < C ∧ ∀ α : ℝ, 0 < α → α ≤ 1 → ∀ ε : ℝ, 0 < ε →
    ∀ z : V, ∀ d : ℝ, 0 < d →
    (∫ v in Metric.ball z d, singular α ε v z) ≤ C*d^(3-α) := by
  have hu := singularUnitVolume_nonneg
  refine ⟨4 * singularUnitVolume + 1, by positivity, ?_⟩
  intro α ha ha1 ε he z d hd
  by_cases hf : IntegrableOn (fun v => singular α ε v z) (Metric.ball z d)
  · obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (d / √ε)
      (by norm_num : (1 : ℝ) < 2)
    have hsize : d ≤ (2 : ℝ)^j * √ε :=
      ((div_lt_iff₀ (Real.sqrt_pos.2 he)).mp hj).le
    have hthree : d ^ (3 : ℝ) = d ^ (3 : ℕ) := by
      simpa only [Nat.cast_ofNat] using (Real.rpow_natCast d 3)
    calc
      _ ≤ 4 * singularUnitVolume * d^3 * d^(-α) :=
        singular_ball_aux ha ha1 he z j d hd hsize hf
      _ = 4 * singularUnitVolume * d^(3-α) := by
        rw [sub_eq_add_neg, Real.rpow_add hd, hthree,
          mul_assoc (4 * singularUnitVolume)]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (by positivity)
  · change ¬ Integrable (fun v => singular α ε v z)
      (volume.restrict (Metric.ball z d)) at hf
    rw [integral_undef hf]
    positivity

end Cluster

end Landau
