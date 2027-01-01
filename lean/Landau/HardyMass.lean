-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.LineCutoff
public import Landau.FiberEntropy

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

/-- Away from u = 0 the singular weight costs at most 100. -/
private lemma hm_far {a u : ℝ} (ha : 0 < a) (hu : 1/100 < u) :
    ENNReal.ofReal a / ENNReal.ofReal u ≤ ENNReal.ofReal 100 * ENNReal.ofReal a := by
  have hp : 0 < u := by linarith
  rw [← ENNReal.ofReal_div_of_pos hp,
    ← ENNReal.ofReal_mul (show (0:ℝ) ≤ 100 by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ hp]
  nlinarith [mul_pos ha (sub_pos.mpr hu)]

/-- The final constants. -/
private lemma hm_const {D : ℝ} (hd : 0 ≤ D) :
    ENNReal.ofReal 100 * 1 +
      (ENNReal.ofReal (36/7) * (ENNReal.ofReal ((7-1)/4) * ENNReal.ofReal D) +
        ENNReal.ofReal (96/7) * 1) ≤ ENNReal.ofReal (120*(1+D)) := by
  have h1 : (0:ℝ) ≤ (7-1)/4 := by norm_num
  have h2 : (0:ℝ) ≤ 36/7 := by norm_num
  have h3 : (0:ℝ) ≤ 96/7 := by norm_num
  have h4 : (0:ℝ) ≤ 100 := by norm_num
  have h5 : (0:ℝ) ≤ 36/7 * ((7-1)/4 * D) := mul_nonneg h2 (mul_nonneg h1 hd)
  have h6 : (0:ℝ) ≤ 36/7 * ((7-1)/4 * D) + 96/7 := add_nonneg h5 h3
  have e : ENNReal.ofReal 100 * 1 +
      (ENNReal.ofReal (36/7) * (ENNReal.ofReal ((7-1)/4) * ENNReal.ofReal D) +
        ENNReal.ofReal (96/7) * 1) =
      ENNReal.ofReal (100 + (36/7 * ((7-1)/4 * D) + 96/7)) := by
    rw [ENNReal.ofReal_add h4 h6, ENNReal.ofReal_add h5 h3,
      ENNReal.ofReal_mul h2, ENNReal.ofReal_mul h1]
    simp only [mul_one]
  rw [e]
  apply ENNReal.ofReal_le_ofReal
  linarith

theorem hardy_seven (hh : Hardy) {F : Field 5} (hf : positiveSmooth F)
    {D : ℝ} (hd : 0 ≤ D) (hcost : production 0 F ≤ ENNReal.ofReal D) :
    (∫⁻ x, ENNReal.ofReal (F x) / ENNReal.ofReal (collinearity x) ∂πN 5) ≤
      ENNReal.ofReal (120*(1+D)) := by
  obtain ⟨hsm, hpos, hden⟩ := hf
  obtain ⟨χ, hc⟩ := line_cutoff
  have hone : ∀ t ∈ Icc (0:ℝ) (1/100), χ t = 1 := by
    obtain ⟨_, _, _, _, h, _⟩ := hc
    exact h
  have hg : ContDiff ℝ ∞ (fun x => √(F x)) :=
    hsm.sqrt (fun x => (hpos x).ne')
  have hsq : ∀ x, √(F x) ^ 2 = F x := fun x => Real.sq_sqrt (hpos x).le
  have hC : Count 5 = 7 := by norm_num [Count]
  have hmF : Measurable (fun x => ENNReal.ofReal (F x)) := hden.meas.ennreal_ofReal
  have hmass : (∫⁻ x, ENNReal.ofReal (F x) ∂πN 5) = 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal (density_integrable hden) hden.nonneg
    rw [hden.mass, ENNReal.ofReal_one] at h
    exact h.symm
  have hsqint : (∫⁻ x, ENNReal.ofReal (√(F x) ^ 2) ∂πN 5) = 1 := by
    simp only [hsq]
    exact hmass
  have hred : reduced (fun x => √(F x)) ≤
      ENNReal.ofReal ((7-1)/4) * ENNReal.ofReal D := by
    have h := (quadratic_consequences (f := fun x => √(F x)) (F := F) hg hg).2
    rw [hC] at h
    exact h.trans (mul_le_mul' le_rfl hcost)
  have hsing : singularMass (fun x => √(F x)) χ ≤
      ENNReal.ofReal (36/7) * (ENNReal.ofReal ((7-1)/4) * ENNReal.ofReal D) +
        ENNReal.ofReal (96/7) * 1 := by
    have h := hh (1/100) χ hc 5 (by norm_num) (fun x => √(F x)) hg
    rw [hC] at h
    refine h.trans (add_le_add (mul_le_mul' le_rfl hred) (mul_le_mul' le_rfl ?_))
    exact (setLIntegral_le_lintegral _ _).trans hsqint.le
  have hpt : ∀ᵐ x ∂πN 5,
      ENNReal.ofReal (F x) / ENNReal.ofReal (collinearity x) ≤
        ENNReal.ofReal 100 * ENNReal.ofReal (F x) +
          ENNReal.ofReal (χ (collinearity x) * √(F x) ^ 2) /
            ENNReal.ofReal (collinearity x) := by
    filter_upwards [gas_shell 5] with x hx
    have hxs : x ∈ shell 5 := by
      unfold shell
      exact hx
    have hb := collinear_bounds hxs
    by_cases hu : collinearity x ≤ 1/100
    · rw [hsq x, hone _ (Set.mem_Icc.mpr ⟨hb.1, hu⟩), one_mul]
      exact le_add_self
    · exact (hm_far (hpos x) (not_le.mp hu)).trans le_self_add
  have e1 : (∫⁻ x, (ENNReal.ofReal 100 * ENNReal.ofReal (F x) +
          ENNReal.ofReal (χ (collinearity x) * √(F x) ^ 2) /
            ENNReal.ofReal (collinearity x)) ∂πN 5) =
      (∫⁻ x, ENNReal.ofReal 100 * ENNReal.ofReal (F x) ∂πN 5) +
        ∫⁻ x, ENNReal.ofReal (χ (collinearity x) * √(F x) ^ 2) /
            ENNReal.ofReal (collinearity x) ∂πN 5 :=
    lintegral_add_left (hmF.const_mul _) _
  have e2 : (∫⁻ x, ENNReal.ofReal 100 * ENNReal.ofReal (F x) ∂πN 5) =
      ENNReal.ofReal 100 * 1 := by
    rw [lintegral_const_mul _ hmF, hmass]
  have hsing' : (∫⁻ x, ENNReal.ofReal (χ (collinearity x) * √(F x) ^ 2) /
            ENNReal.ofReal (collinearity x) ∂πN 5) ≤
      ENNReal.ofReal (36/7) * (ENNReal.ofReal ((7-1)/4) * ENNReal.ofReal D) +
        ENNReal.ofReal (96/7) * 1 := hsing
  refine (lintegral_mono_ae hpt).trans ?_
  rw [e1, e2]
  exact (add_le_add le_rfl hsing').trans (hm_const hd)

end Landau
