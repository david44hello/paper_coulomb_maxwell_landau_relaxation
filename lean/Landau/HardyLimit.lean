-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GasReference
public import Landau.Frame

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private theorem hardy_inv_mono (t : ℝ) :
    Monotone (fun k : ℕ =>
      (ENNReal.ofReal (t + ((k : ℝ) + 1)⁻¹))⁻¹) := by
  intro i j hij
  apply ENNReal.inv_le_inv.mpr
  apply ENNReal.ofReal_le_ofReal
  refine add_le_add le_rfl ?_
  have hij' : (i : ℝ) + 1 ≤ (j : ℝ) + 1 :=
    add_le_add (by exact_mod_cast hij) le_rfl
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hij'

private theorem hardy_inv_continuous :
    Continuous (fun t : ℝ => (ENNReal.ofReal t)⁻¹) := by
  have hinv : Continuous (fun z : ℝ≥0∞ => z⁻¹) := by
    fun_prop
  exact hinv.comp ENNReal.continuous_ofReal

private theorem hardy_inv_iSup (t : ℝ) :
    (ENNReal.ofReal t)⁻¹ =
      ⨆ k : ℕ, (ENNReal.ofReal (t + ((k : ℝ) + 1)⁻¹))⁻¹ := by
  have hzero : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0))
  have hadd : Tendsto (fun k : ℕ => t + ((k : ℝ) + 1)⁻¹) atTop (𝓝 t) := by
    simpa only [add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => t) atTop (𝓝 t)).add hzero
  have hlim : Tendsto (fun k : ℕ =>
      (ENNReal.ofReal (t + ((k : ℝ) + 1)⁻¹))⁻¹)
      atTop (𝓝 (ENNReal.ofReal t)⁻¹) :=
    (hardy_inv_continuous.tendsto t).comp hadd
  exact tendsto_nhds_unique hlim (tendsto_atTop_iSup (hardy_inv_mono t))

theorem mass_limit {n : ℕ} {f : Field n} (hf : Continuous f)
    (χ : ℝ → ℝ) (hc : Continuous χ)
    (hcol : Measurable (collinearity (n := n))) (hn : ∀ x ∈ shell n, 0 ≤ collinearity x) :
    singularMass f χ = ⨆ k : ℕ, ∫⁻ x, ENNReal.ofReal (χ (collinearity x) * (f x)^2) /
      ENNReal.ofReal (collinearity x + ((k:ℝ)+1)⁻¹) ∂πN n := by
  let A : Gas n → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (χ (collinearity x) * (f x)^2)
  let B : ℕ → Gas n → ℝ≥0∞ :=
    fun k x => (ENNReal.ofReal (collinearity x + ((k : ℝ) + 1)⁻¹))⁻¹
  have hA : Measurable A := by
    have hsq : Continuous (fun x => (f x)^2) := by
      simp only [pow_two]
      exact hf.mul hf
    exact ((hc.measurable.comp hcol).mul hsq.measurable).ennreal_ofReal
  have hB : ∀ k, Measurable (B k) := by
    intro k
    have hs : Measurable (fun x : Gas n =>
        collinearity x + ((k : ℝ) + 1)⁻¹) :=
      hcol.add measurable_const
    exact hardy_inv_continuous.measurable.comp hs
  have hm : Monotone (fun k : ℕ => fun x => A x * B k x) := by
    intro i j hij x
    exact mul_le_mul_of_nonneg_left
      (hardy_inv_mono (collinearity x) hij) bot_le
  calc
    singularMass f χ =
        ∫⁻ x, ⨆ k : ℕ, A x * B k x ∂πN n := by
      unfold singularMass
      refine lintegral_congr_ae (Eventually.of_forall fun x => ?_)
      change A x * (ENNReal.ofReal (collinearity x))⁻¹ =
        ⨆ k : ℕ, A x * B k x
      rw [← ENNReal.mul_iSup]
      exact congrArg (fun y : ℝ≥0∞ => A x * y)
        (hardy_inv_iSup (collinearity x))
    _ = _ := by
      exact lintegral_iSup (μ := πN n) (f := fun k x => A x * B k x)
        (fun k => hA.mul (hB k)) hm

end Landau
