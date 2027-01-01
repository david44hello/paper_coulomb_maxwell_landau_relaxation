-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Isotropy
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Isotropic
variable {n : ℕ}

private lemma measure_eq_of_lintegral_eq {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α}
    (h : ∀ f : α → ℝ≥0∞, Measurable f →
      (∫⁻ x, f x ∂μ) = ∫⁻ x, f x ∂ν) :
    μ = ν := by
  apply Measure.ext
  intro s hs
  simpa [lintegral_indicator hs, lintegral_const] using
    h (s.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hs)

private lemma affineTest_joint_measurable (n : ℕ) :
    Measurable (fun p : Parameters × Gas n => affineTest p.1 p.2) := by
  apply Continuous.measurable
  apply continuous_pi
  intro i
  change Continuous (fun p : Parameters × Gas n =>
    p.1.1 + √(p.1.2) • p.2 i)
  fun_prop

private lemma invariant_average {X G : Type*}
    [MeasurableSpace X] [MeasurableSpace G]
    (μ : Measure X) [SigmaFinite μ]
    (ν : Measure G) [IsProbabilityMeasure ν]
    (act : G → X → X)
    (hact : Measurable (fun p : G × X => act p.1 p.2))
    (hpres : ∀ᵐ g ∂ν, MeasurePreserving (act g) μ μ)
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, ∫⁻ g, f (act g x) ∂ν ∂μ) = ∫⁻ x, f x ∂μ := by
  have hm : Measurable (fun p : X × G => f (act p.2 p.1)) :=
    hf.comp (hact.comp (measurable_snd.prodMk measurable_fst))
  calc
    _ = ∫⁻ g, ∫⁻ x, f (act g x) ∂μ ∂ν := by
      apply lintegral_lintegral_swap
      first
      | exact hm.aemeasurable
      | exact hm
    _ = ∫⁻ _g : G, (∫⁻ x, f x ∂μ) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hpres] with g hg
      have hmap : (∫⁻ x, f x ∂μ.map (act g)) =
          ∫⁻ x, f (act g x) ∂μ :=
        lintegral_map hf hg.measurable
      rw [hg.map_eq] at hmap
      exact hmap.symm
    _ = ∫⁻ x, f x ∂μ := by
      simp [lintegral_const]

set_option maxHeartbeats 1000000 in
theorem plane_change (A : Average n)
    (avg : ∀ {x : Gas n}, x ∈ shell n → ∀ f : Gas n → ℝ≥0∞, Measurable f →
      (∫⁻ U, f (move U x) ∂A.μ) = ∫⁻ y, f y ∂πN n)
    (comm : ∀ {U : Op n}, Orth U → ∀ (u : V) (T : ℝ) (x : Gas n),
      move U (affine u T x) = affine u T (move U x))
    (pres : ∀ U : Op n, Orth U → MeasurePreserving (move U) (flatVol n) (flatVol n))
    (restore : ∀ᵐ x ∂flatVol n, 0 < (sampleStats x).2 ∧ gasRadial x ∈ shell n ∧
      affineTest (sampleStats x) (gasRadial x) = x)
    (hs : SigmaFinite ((flatVol n).map sampleStats)) :
    PolarProduct n ((flatVol n).map sampleStats) := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  letI : IsProbabilityMeasure A.μ := A.prob
  letI : SigmaFinite (flatVol n) := by
    unfold flatVol
    infer_instance
  letI : SigmaFinite ((flatVol n).map sampleStats) := hs
  have ha := affineTest_joint_measurable n
  refine ⟨hs, ?_, ha, ?_⟩
  · have hpos : MeasurableSet {z : Parameters | 0 < z.2} :=
      measurableSet_lt measurable_const measurable_snd
    rw [ae_map_iff (stats_measurable n).aemeasurable hpos]
    exact restore.mono fun x hx => hx.1
  · change Measure.map (fun p : Parameters × Gas n => affineTest p.1 p.2)
      (((flatVol n).map sampleStats).prod (πN n)) = flatVol n
    apply measure_eq_of_lintegral_eq
    intro f hf
    have hfa : Measurable (fun p : Parameters × Gas n =>
        f (affineTest p.1 p.2)) :=
      hf.comp ha
    have hinner : Measurable (fun z : Parameters =>
        ∫⁻ y : Gas n, f (affineTest z y) ∂πN n) :=
      hfa.lintegral_prod_right
    have hpres : ∀ᵐ U ∂A.μ,
        MeasurePreserving (move U) (flatVol n) (flatVol n) :=
      A.support.mono fun U hU => pres U hU
    rw [lintegral_map hf ha]
    calc
      _ = ∫⁻ z, ∫⁻ y, f (affineTest z y) ∂πN n
          ∂(flatVol n).map sampleStats := by
            apply lintegral_prod
            exact hfa.aemeasurable
      _ = ∫⁻ x, ∫⁻ y, f (affineTest (sampleStats x) y) ∂πN n
          ∂flatVol n :=
            lintegral_map hinner (stats_measurable n)
      _ = ∫⁻ x, ∫⁻ U, f (move U x) ∂A.μ ∂flatVol n := by
            apply lintegral_congr_ae
            filter_upwards [restore] with x hx
            have havg := avg hx.2.1
              (fun y => f (affineTest (sampleStats x) y))
              (hf.comp (measurable_affine (n := n) (sampleStats x)))
            refine havg.symm.trans ?_
            apply lintegral_congr_ae
            filter_upwards [A.support] with U hU
            change f (affine (sampleStats x).1 (sampleStats x).2
              (move U (gasRadial x))) = f (move U x)
            rw [← comm hU]
            exact congrArg (fun y => f (move U y)) hx.2.2
      _ = ∫⁻ x, f x ∂flatVol n :=
            invariant_average (flatVol n) A.μ (move (n := n))
              (move_measurable n) hpres f hf

end Isotropic

end Landau
