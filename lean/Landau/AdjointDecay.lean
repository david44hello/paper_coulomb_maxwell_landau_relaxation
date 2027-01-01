-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference
public import Landau.EntropyBasic

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma shell_eta_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ eta t := by
  rcases ht.eq_or_lt with he | hp
  · subst t
    simp [eta]
  · have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hl
    have hm := mul_le_mul_of_nonneg_left hl hp.le
    rw [mul_sub, mul_inv_cancel₀ hp.ne', mul_one, mul_neg] at hm
    unfold eta
    linarith

private def shellGibbs (n : ℕ) (t : ℝ) : ℝ :=
  eta t / Count n

private lemma shellGibbs_continuous (n : ℕ) :
    Continuous (shellGibbs n) := by
  unfold shellGibbs eta
  exact ((Real.continuous_mul_log.sub continuous_id).add continuous_const).div_const _

private lemma shell_lintegral_top {n : ℕ} {u : Field n}
    (hu : Measurable u)
    (hn : ∀ᵐ x ∂πN n, 0 ≤ u x)
    (hni : ¬ Integrable u (πN n)) :
    (∫⁻ x, ENNReal.ofReal (u x) ∂πN n) = ⊤ := by
  by_contra hne
  apply hni
  refine ⟨hu.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_eq_of_lt ?_ (lt_top_iff_ne_top.mpr hne)
  apply lintegral_congr_ae
  filter_upwards [hn] with x hx
  exact Real.enorm_eq_ofReal hx

private lemma shell_entropy_eq_lintegral {n : ℕ} {p : Field n}
    (hp : Density (πN n) p) :
    entropy p = ∫⁻ x, ENNReal.ofReal (shellGibbs n (p x)) ∂πN n := by
  haveI := gas_probability n
  have hc : 0 < Count n := by
    unfold Count
    positivity
  have hi : Integrable p (πN n) := density_integrable hp
  have hone : Integrable (fun _ : Gas n => (1 : ℝ)) (πN n) :=
    integrable_const 1
  have hm : Measurable (fun x => shellGibbs n (p x)) :=
    (shellGibbs_continuous n).measurable.comp hp.meas
  have hn : ∀ᵐ x ∂πN n, 0 ≤ shellGibbs n (p x) := by
    filter_upwards [hp.nonneg] with x hx
    exact div_nonneg (shell_eta_nonneg hx) hc.le
  unfold entropy
  split_ifs with hfin
  · change Integrable (fun x => p x * log (p x)) (πN n) at hfin
    have hsub : Integrable (fun x => p x * log (p x) - p x) (πN n) :=
      hfin.sub hi
    have heta : Integrable (fun x => eta (p x)) (πN n) :=
      hsub.add hone
    have hg : Integrable (fun x => shellGibbs n (p x)) (πN n) :=
      heta.div_const _
    have he : (∫ x, eta (p x) ∂πN n) = H (πN n) p := by
      unfold eta H
      rw [integral_add hsub hone, integral_sub hfin hi, hp.mass]
      simp
    rw [← ofReal_integral_eq_lintegral_ofReal hg hn]
    unfold shellGibbs h
    simp only [div_eq_mul_inv, integral_mul_const, he]
  · symm
    apply shell_lintegral_top hm hn
    intro hg
    have hmul : Integrable (fun x => shellGibbs n (p x) * Count n) (πN n) :=
      hg.mul_const _
    have heta : Integrable (fun x => eta (p x)) (πN n) := by
      simpa only [shellGibbs, div_mul_cancel₀ _ hc.ne'] using hmul
    have hrec : Integrable (fun x => eta (p x) - 1 + p x) (πN n) :=
      (heta.sub hone).add hi
    apply hfin
    unfold FiniteH
    simpa only [eta, add_sub_cancel_right, sub_add_cancel] using hrec

theorem shell_lsc {n : ℕ} (q : ℕ → Field n) (f : Field n)
    (hq : ∀ k, Density (πN n) (q k) ∧ FiniteH (πN n) (q k))
    (hf : Density (πN n) f)
    (conv : ∀ᵐ x ∂πN n, Tendsto (fun k => q k x) atTop (𝓝 (f x))) :
    entropy f ≤ liminf (fun k => entropy (q k)) atTop := by
  let G : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (shellGibbs n t)
  have hG : Continuous G :=
    ENNReal.continuous_ofReal.comp (shellGibbs_continuous n)
  have hm : ∀ k, Measurable (fun x => G (q k x)) := by
    intro k
    exact hG.measurable.comp (hq k).1.meas
  have heq : (fun k => entropy (q k)) =
      (fun k => ∫⁻ x, G (q k x) ∂πN n) := by
    funext k
    exact shell_entropy_eq_lintegral (hq k).1
  rw [heq, shell_entropy_eq_lintegral hf]
  calc
    _ = ∫⁻ x, liminf (fun k => G (q k x)) atTop ∂πN n := by
      apply lintegral_congr_ae
      filter_upwards [conv] with x hx
      have ht : Tendsto (fun k => G (q k x)) atTop (𝓝 (G (f x))) :=
        (hG.tendsto (f x)).comp hx
      exact ht.liminf_eq.symm
    _ ≤ _ := lintegral_liminf_le hm

end Landau
