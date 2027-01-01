-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FrameBasics

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open ProbabilityTheory
variable {n : ℕ}

theorem row_bounded (L : List (Row n)) :
    ∀ᵐ x ∂rowLaw L, ‖x‖ ≤ 1 := by
  apply (ae_map_iff (row_measurable L).aemeasurable
    (measurableSet_le measurable_id.norm measurable_const)).mpr
  refine Eventually.of_forall fun x => ?_
  change ‖direction L x‖ ≤ 1
  unfold direction
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases hz : remaining L x = 0
  · simp [hz]
  · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

theorem direction_pair_measurable :
    Measurable (fun z : Row n × Row n => direction [z.1] z.2) := by
  have hc : Measurable (centerRow (n := n)) := by
    let e : Row n ≃L[ℝ] (Idx n → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Idx n => ℝ)
    have h (i : Idx n) := (continuous_apply i).comp e.continuous
    exact (e.symm.continuous.comp
      (continuous_pi fun i => (h i).sub ((continuous_finsetSum _ (fun j _ => h j)).div_const
        (Count n)))).measurable
  have hr : Measurable (fun z : Row n × Row n => remaining [z.1] z.2) := by
    simp only [remaining, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact (hc.comp measurable_snd).sub
      ((measurable_fst.inner (𝕜 := ℝ) (hc.comp measurable_snd)).smul measurable_fst)
  exact hr.norm.inv.smul hr

theorem direction_triple_measurable :
    Measurable (fun z : (Row n × Row n) × Row n => direction [z.1.1,z.1.2] z.2) := by
  have hc : Measurable (centerRow (n := n)) := by
    let e : Row n ≃L[ℝ] (Idx n → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Idx n => ℝ)
    have h (i : Idx n) := (continuous_apply i).comp e.continuous
    exact (e.symm.continuous.comp
      (continuous_pi fun i => (h i).sub ((continuous_finsetSum _ (fun j _ => h j)).div_const
        (Count n)))).measurable
  have hr : Measurable (fun z : (Row n × Row n) × Row n =>
      remaining [z.1.1,z.1.2] z.2) := by
    simp only [remaining, List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    exact (hc.comp measurable_snd).sub
      (((measurable_fst.fst.inner (𝕜 := ℝ) (hc.comp measurable_snd)).smul measurable_fst.fst).add
        ((measurable_fst.snd.inner (𝕜 := ℝ) (hc.comp measurable_snd)).smul measurable_fst.snd))
  exact hr.norm.inv.smul hr

theorem rowMean_measurable (C : Spectrum) {f : Field n} (hf : Continuous f) :
    Measurable (fun z : Row n × Row n => rowMean C f z.1 z.2) := by
  let g := fun z : (Row n × Row n) × Row n => f (assemble C z.1.1 z.1.2 z.2)
  have ha : Continuous (fun z : (Row n × Row n) × Row n => assemble C z.1.1 z.1.2 z.2) := by
    unfold assemble
    fun_prop
  have hg : Continuous g := hf.comp ha
  have hm := hg.measurable.comp (measurable_fst.prodMk direction_triple_measurable)
  have h := (hm.stronglyMeasurable.integral_prod_right' (ν := stdGaussian (Row n))).measurable
  have he (z : Row n × Row n) :
      rowMean C f z.1 z.2 =
        ∫ w, f (assemble C z.1 z.2 (direction [z.1,z.2] w)) ∂stdGaussian (Row n) := by
    unfold rowMean rowLaw
    exact integral_map (row_measurable _).aemeasurable
      ((hg.comp ((continuous_const (y := z)).prodMk continuous_id)).aestronglyMeasurable)
  simp_rw [he]
  exact h

theorem rowMeanOne_measurable (C : Spectrum) {f : Field n} (hf : Continuous f) :
    Measurable (rowMeanOne C f) := by
  have hg := rowMean_measurable C hf
  have hm := hg.comp (measurable_fst.prodMk direction_pair_measurable)
  have h := (hm.stronglyMeasurable.integral_prod_right' (ν := stdGaussian (Row n))).measurable
  have he (u : Row n) :
      rowMeanOne C f u =
        ∫ v, rowMean C f u (direction [u] v) ∂stdGaussian (Row n) := by
    unfold rowMeanOne rowLaw
    exact integral_map (row_measurable _).aemeasurable
      ((hg.comp ((measurable_const (a := u)).prodMk measurable_id)).aestronglyMeasurable)
  rw [funext he]
  exact h

end Landau
