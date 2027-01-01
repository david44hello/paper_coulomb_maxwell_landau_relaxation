-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss
public import Landau.WindowMean

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma joint_tail_nonneg (L : ℝ) (v : V) :
    0 ≤ energyTail L v := by
  unfold energyTail
  split
  · exact sq_nonneg _
  · exact le_rfl

private lemma joint_tail_measurable (L : ℝ) :
    Measurable (energyTail L) := by
  have hs : Measurable (fun v : V => ‖v‖ ^ 2) := by
    fun_prop
  have ht : MeasurableSet {v : V | L < ‖v‖ ^ 2} :=
    measurableSet_lt measurable_const hs
  unfold energyTail
  exact Measurable.ite ht hs measurable_const

private lemma joint_tail_raw_measurable {n : ℕ} {f : V → ℝ}
    (hf : Measurable f) : Measurable (raw (n := n) f) := by
  have hprod (s : Finset (Idx n)) :
      Measurable (fun x : Gas n => ∏ i ∈ s, f (x i)) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact measurable_const
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      have hm : Measurable (fun x : Gas n => f (x i)) :=
        hf.comp (measurable_pi_apply i)
      exact hm.mul ih
  exact hprod Finset.univ

private lemma joint_tail_eval {n : ℕ} {f : V → ℝ} (hf : Normalized f) :
    MeasurePreserving (fun x : Gas n => x 0) (sampleLaw n f) (lawV f) := by
  letI : IsProbabilityMeasure (lawV f) := law_probability hf
  have hm : Measurable (fun x : Gas n => x 0) := measurable_pi_apply _
  refine ⟨hm, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs]
  let t : Idx n → Set V := fun i => if i = 0 then s else univ
  have he : (fun x : Gas n => x 0) ⁻¹' s = Set.pi univ t := by
    ext x
    change x 0 ∈ s ↔ ∀ i ∈ (univ : Set (Idx n)), x i ∈ t i
    constructor
    · intro hx i _
      by_cases hi : i = 0
      · subst i
        simpa [t] using hx
      · simp [t, hi]
    · intro hx
      simpa [t] using hx 0 (mem_univ _)
  rw [he, sampleLaw, Measure.pi_pi]
  rw [Finset.prod_eq_single (0 : Idx n)]
  · simp [t]
  · intro i _ hi
    simp [t, hi]
  · simp

private lemma joint_tail_pull {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ρ : Measure β} {T : α → β}
    (hT : MeasurePreserving T μ ρ) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g (T x) ∂μ) = ∫⁻ y, g y ∂ρ := by
  rw [← hT.map_eq, lintegral_map hg hT.measurable]

theorem joint_tail {n : ℕ} {ν : Measure Parameters} (hp : PolarProduct n ν)
    {f : V → ℝ} (hf : Normalized f) (L : ℝ)
    (hraw : sampleLaw n f = (flatVol n).withDensity (fun x => ENNReal.ofReal (raw f x))) :
    (∫⁻ z, jointT n L f z ∂ν) = ENNReal.ofReal (nlTail f L) := by
  letI : SigmaFinite ν := hp.1
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  let A : Parameters × Gas n → Gas n := fun p => affineTest p.1 p.2
  have hA : MeasurePreserving A (ν.prod (πN n)) (flatVol n) := hp.2.2
  have heval : MeasurePreserving (fun x : Gas n => x 0)
      (sampleLaw n f) (lawV f) := joint_tail_eval hf
  let a : V → ℝ≥0∞ := fun v => ENNReal.ofReal (energyTail L v)
  have ha : Measurable a := (joint_tail_measurable L).ennreal_ofReal
  let b : Gas n → ℝ≥0∞ := fun x => a (x 0)
  have hb : Measurable b := ha.comp heval.measurable
  let w : Gas n → ℝ≥0∞ := fun x => ENNReal.ofReal (raw f x)
  have hw : Measurable w :=
    (joint_tail_raw_measurable (n := n) hf.density.meas).ennreal_ofReal
  let G : Gas n → ℝ≥0∞ := fun x => w x * b x
  have hG : Measurable G := hw.mul hb
  obtain ⟨hint, hmean⟩ := energy_tail_mean hf L
  calc
    (∫⁻ z, jointT n L f z ∂ν) =
        ∫⁻ z, ∫⁻ x, G (A (z, x)) ∂πN n ∂ν := by
      unfold jointT
      refine lintegral_congr_ae (ae_of_all _ fun z => ?_)
      refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
      change ENNReal.ofReal (energyTail L (affineTest z x 0) * profile f z x) =
        ENNReal.ofReal (profile f z x) * ENNReal.ofReal (energyTail L (affineTest z x 0))
      rw [ENNReal.ofReal_mul (joint_tail_nonneg L (affineTest z x 0)), mul_comm]
    _ = ∫⁻ p, G (A p) ∂ν.prod (πN n) := by
      symm
      apply lintegral_prod
      exact (hG.comp hA.measurable).aemeasurable
    _ = ∫⁻ x, G x ∂flatVol n :=
      joint_tail_pull hA hG
    _ = ∫⁻ x, b x ∂sampleLaw n f := by
      rw [hraw]
      symm
      apply lintegral_withDensity_eq_lintegral_mul
      · exact hw
      · exact hb
    _ = ∫⁻ v, a v ∂lawV f :=
      joint_tail_pull heval ha
    _ = ENNReal.ofReal (nlTail f L) := by
      rw [← hmean]
      exact (ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ (joint_tail_nonneg L))).symm

end Landau
