-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Regularization

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma pair_regular_mono (v : V) (γ : ℝ) (hγ : γ ≤ 0) :
    Monotone (fun k : ℕ =>
      (ENNReal.ofReal (‖v‖^2 + ((k:ℝ)+1)⁻¹))^(γ/2)) := by
  intro i j hij
  have hε : ((j : ℝ) + 1)⁻¹ ≤ ((i : ℝ) + 1)⁻¹ := by
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact add_le_add (by exact_mod_cast hij) le_rfl
  have hb := ENNReal.ofReal_le_ofReal
    (add_le_add (le_refl (‖v‖ ^ 2)) hε)
  have hp : 0 ≤ -(γ / 2) := by linarith
  have hpow := ENNReal.rpow_le_rpow hb hp
  simpa only [← ENNReal.rpow_neg, neg_neg] using
    (ENNReal.inv_le_inv.mpr hpow)

private lemma continuous_pair_power (γ : ℝ) :
    Continuous (fun t : ℝ => (ENNReal.ofReal t) ^ (γ / 2)) := by
  have hr : Continuous (fun t : ℝ≥0∞ => t ^ (γ / 2)) := by
    first
    | apply ENNReal.continuous_rpow_const
    | fun_prop
  exact hr.comp ENNReal.continuous_ofReal

theorem pair_regular_limit {v : V} (γ : ℝ) (hg : γ ≤ 0) :
    (⨆ k : ℕ, (ENNReal.ofReal (‖v‖^2 + ((k:ℝ)+1)⁻¹))^(γ/2)) = pairWeight γ v := by
  have hz : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹)
      atTop (𝓝 (0 : ℝ)) := by
    have hdiv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1))
        atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [one_div] using hdiv
  have hadd : Continuous (fun t : ℝ => ‖v‖ ^ 2 + t) := by
    fun_prop
  have hlim := (((continuous_pair_power γ).comp hadd).tendsto 0).comp hz
  refine tendsto_nhds_unique
    (tendsto_atTop_iSup (pair_regular_mono v γ hg)) ?_
  simpa only [Function.comp_def, add_zero, pairWeight] using hlim

theorem regular_integral_limit {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (v g : Ω → V) (hv : Measurable v) (hg : AEStronglyMeasurable g μ)
    {γ : ℝ} (hγ : γ ≤ 0) :
    (⨆ k : ℕ, ∫⁻ x, (ENNReal.ofReal (‖v x‖^2 + ((k:ℝ)+1)⁻¹))^(γ/2) *
        ENNReal.ofReal (‖g x‖^2) ∂μ) =
      ∫⁻ x, pairWeight γ (v x) * ENNReal.ofReal (‖g x‖^2) ∂μ := by
  let F : ℕ → Ω → ℝ≥0∞ := fun k x =>
    (ENNReal.ofReal (‖v x‖^2 + ((k:ℝ)+1)⁻¹))^(γ/2) *
      ENNReal.ofReal (‖g x‖^2)
  have hmeas : ∀ k, AEMeasurable (F k) μ := by
    intro k
    have hadd : Continuous (fun w : V => ‖w‖^2 + ((k:ℝ)+1)⁻¹) := by
      fun_prop
    have hw := (continuous_pair_power γ).comp hadd
    have hsq : Continuous (fun w : V => ENNReal.ofReal (‖w‖^2)) := by
      have hs : Continuous (fun w : V => ‖w‖^2) := by
        fun_prop
      exact ENNReal.continuous_ofReal.comp hs
    exact (hw.measurable.comp hv).aemeasurable.mul
      (hsq.measurable.comp_aemeasurable hg.aemeasurable)
  have hmono : Monotone F := by
    intro i j hij x
    exact mul_le_mul_of_nonneg_right
      (pair_regular_mono (v x) γ hγ hij) bot_le
  calc
    _ = ∫⁻ x, ⨆ k : ℕ, F k x ∂μ := by
      symm
      apply lintegral_iSup' hmeas
      first
      | exact hmono
      | filter_upwards with x
        intro i j hij
        exact hmono hij x
    _ = _ := by
      simp only [F, ← pair_regular_limit γ hγ, ENNReal.iSup_mul]

end Landau
