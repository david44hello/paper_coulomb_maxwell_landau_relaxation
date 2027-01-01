-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference
public import Landau.EntropyBasic
public import Landau.EnergyMoment

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma wl_count_pos (n : ℕ) : 0 < Count n := by
  unfold Count
  positivity

private lemma wl_eta_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ eta y := by
  unfold eta
  rcases hy.eq_or_lt with h | h
  · simp [← h]
  · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
    rw [Real.log_inv] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog hy
    rw [mul_sub, mul_inv_cancel₀ h.ne', mul_one, mul_neg] at hm
    linarith

private lemma wl_norm_bound (n : ℕ) :
    ∀ᵐ x ∂πN n, ∀ i : Idx n, ‖x i‖ ≤ √(3 * Count n) := by
  filter_upwards [gas_shell n] with x hx
  intro i
  have hi : ‖x i‖ ^ 2 ≤ energy x := by
    unfold energy
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [hx.1] at hi
  simpa only [Real.sqrt_sq (norm_nonneg (x i))] using Real.sqrt_le_sqrt hi

private lemma wl_sum_const (n : ℕ) (b : ℝ) :
    (∑ _i : Idx n, b) = b * Count n := by
  simp [Idx, Count, mul_comm]

private lemma wl_avg_le {n : ℕ} {f : Idx n → ℝ} {B : ℝ}
    (hf : ∀ i, f i ≤ B) :
    (∑ i, f i) / Count n ≤ B := by
  apply (div_le_iff₀ (wl_count_pos n)).2
  rw [← wl_sum_const n B]
  exact Finset.sum_le_sum fun i _ => hf i

private lemma wl_one_le_avg {n : ℕ} {f : Idx n → ℝ}
    (hf : ∀ i, 1 ≤ f i) :
    1 ≤ (∑ i, f i) / Count n := by
  apply (le_div_iff₀ (wl_count_pos n)).2
  rw [← wl_sum_const n 1]
  exact Finset.sum_le_sum fun i _ => hf i

private lemma wl_integral_lower {n : ℕ} {G W : Field n}
    (hG : Integrable G (πN n)) (h0 : ∀ᵐ x ∂πN n, 0 ≤ G x)
    (hw : Measurable W) (h1 : ∀ x, 1 ≤ W x)
    (hB : ∃ B : ℝ, ∀ᵐ x ∂πN n, W x ≤ B) :
    (∫ x, G x ∂πN n) ≤ ∫ x, G x * W x ∂πN n := by
  obtain ⟨B, hB⟩ := hB
  have hGW : Integrable (fun x => G x * W x) (πN n) := by
    refine (hG.norm.mul_const B).mono'
      (hG.aestronglyMeasurable.mul hw.aestronglyMeasurable) ?_
    filter_upwards [hB] with x hx
    change ‖G x * W x‖ ≤ ‖G x‖ * B
    rw [norm_mul, Real.norm_of_nonneg (le_trans zero_le_one (h1 x))]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)
  refine integral_mono_ae hG hGW ?_
  filter_upwards [h0] with x hx
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (h1 x) hx

theorem weight_lower {n : ℕ} {F : Field n} (hg : Good F)
    {W : Field n} (hw : Measurable W) (h1 : ∀ x, 1 ≤ W x)
    (hB : ∃ B : ℝ, ∀ᵐ x ∂πN n, W x ≤ B) :
    h (πN n) F ≤ weighted F W := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hi : Integrable F (πN n) := density_integrable hg.1
  have hlog : Integrable (fun x => F x * log (F x)) (πN n) := hg.2.2
  have hsub : Integrable (fun x => F x * log (F x) - F x) (πN n) :=
    hlog.sub hi
  have hc : Integrable (fun _ : Gas n => (1 : ℝ)) (πN n) :=
    integrable_const _
  have he : Integrable (fun x => eta (F x)) (πN n) :=
    hsub.add hc
  have heq : (∫ x, eta (F x) ∂πN n) = H (πN n) F := by
    unfold eta H
    rw [integral_add hsub hc, integral_sub hlog hi, hg.1.mass]
    simp
  unfold h weighted
  refine div_le_div_of_nonneg_right ?_ (wl_count_pos n).le
  rw [← heq]
  refine wl_integral_lower he ?_ hw h1 hB
  filter_upwards [hg.1.nonneg] with x hx
  exact wl_eta_nonneg hx

theorem power_lower {n : ℕ} {F : Field n} (hg : Good F) {k : ℝ} (hk : 1 < k) :
    1 ≤ moment (πN n) F k ∧ h (πN n) F ≤ weighted F (powerWeight k) := by
  have hN := wl_count_pos n
  constructor
  · have he : ∀ᵐ x ∂πN n, energy x = 3 * Count n := by
      filter_upwards [gas_shell n] with x hx
      exact hx.1
    exact moment_lower hg.1 hg.2.1 (fun e => gas_permute e)
      he (by linarith) hk
  · apply weight_lower hg
    · unfold powerWeight
      fun_prop
    · intro x
      unfold powerWeight
      apply le_add_of_nonneg_right
      apply div_nonneg _ hN.le
      exact Finset.sum_nonneg fun i _ =>
        Real.rpow_nonneg (norm_nonneg _) _
    · refine ⟨1 + (√(3 * Count n)) ^ (2 * k), ?_⟩
      filter_upwards [wl_norm_bound n] with x hx
      unfold powerWeight
      refine add_le_add le_rfl (wl_avg_le ?_)
      intro i
      exact Real.rpow_le_rpow (norm_nonneg _) (hx i) (by linarith)

theorem exp_lower {n : ℕ} {F : Field n} (hg : Good F) {β a : ℝ}
    (hb : 0 < β) (ha : 0 < a) :
    1 ≤ expMoment F β a ∧ h (πN n) F ≤ weighted F (expWeight β a) := by
  have hterm : ∀ (x : Gas n) (i : Idx n), 1 ≤ exp (a * ‖x i‖ ^ β) := by
    intro x i
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr
      (mul_nonneg ha.le (Real.rpow_nonneg (norm_nonneg _) _))
  let B : ℝ := exp (a * (√(3 * Count n)) ^ β)
  have hupper : ∀ᵐ x ∂πN n, ∀ i : Idx n, exp (a * ‖x i‖ ^ β) ≤ B := by
    filter_upwards [wl_norm_bound n] with x hx
    intro i
    unfold B
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hx i) hb.le) ha.le)
  constructor
  · calc
      1 = ∫ x, F x ∂πN n := hg.1.mass.symm
      _ ≤ ∫ x, F x * exp (a * ‖x 0‖ ^ β) ∂πN n := by
        refine wl_integral_lower (W := fun x => exp (a * ‖x 0‖ ^ β))
          (density_integrable hg.1) hg.1.nonneg ?_
          (fun x => hterm x 0) ⟨B, ?_⟩
        · fun_prop
        · filter_upwards [hupper] with x hx
          exact hx 0
      _ = expMoment F β a := by
        unfold expMoment
        apply integral_congr_ae
        filter_upwards with x
        exact mul_comm _ _
  · apply weight_lower hg
    · unfold expWeight
      fun_prop
    · intro x
      unfold expWeight
      exact wl_one_le_avg (hterm x)
    · refine ⟨B, ?_⟩
      filter_upwards [hupper] with x hx
      unfold expWeight
      exact wl_avg_le hx

end Landau
