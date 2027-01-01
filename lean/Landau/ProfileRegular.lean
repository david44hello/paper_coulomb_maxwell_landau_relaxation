-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss
public import Landau.WindowIntegrable

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

open MeasureTheory.Measure in
private lemma profile_factors_nonneg {n : ℕ} {f : V → ℝ} (hf : Normalized f) :
    ∀ᵐ x ∂Measure.pi (fun _ : Idx n => (volume : Measure V)),
      ∀ i, 0 ≤ f (x i) := by
  rw [ae_all_iff]
  intro i
  have he : QuasiMeasurePreserving (fun x : Gas n => x i)
      (Measure.pi (fun _ : Idx n => (volume : Measure V)))
      (volume : Measure V) := by
    apply quasiMeasurePreserving_eval
  exact he.ae hf.density.nonneg

theorem profile_regular {n : ℕ} {ν : Measure Parameters} (hp : PolarProduct n ν)
    {f : V → ℝ} (hf : Normalized f) :
    (∀ᵐ z ∂ν, Integrable (profile (n := n) f z) (πN n) ∧
      ∀ᵐ x ∂πN n, ∀ i, 0 ≤ f (affineTest z x i)) ∧
    (∫⁻ z, ENNReal.ofReal (total n f z) ∂ν) = 1 := by
  letI : SigmaFinite ν := hp.1
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have hraw := raw_integrable (n := n) hf
  rw [← hp.2.2.map_eq] at hraw
  have hprod : Integrable
      (fun p : Parameters × Gas n => profile f p.1 p.2)
      (ν.prod (πN n)) :=
    (integrable_map_measure hraw.1.aestronglyMeasurable
      hp.2.2.measurable.aemeasurable).mp hraw.1
  have hsections : ∀ᵐ z ∂ν, Integrable (profile (n := n) f z) (πN n) :=
    ((integrable_prod_iff hprod.aestronglyMeasurable).mp hprod).1
  have hfactors : ∀ᵐ p ∂ν.prod (πN n),
      ∀ i, 0 ≤ f (affineTest p.1 p.2 i) :=
    hp.2.2.quasiMeasurePreserving.ae (profile_factors_nonneg (n := n) hf)
  have hnonneg : ∀ᵐ z ∂ν, ∀ᵐ x ∂πN n, ∀ i, 0 ≤ f (affineTest z x i) :=
    Measure.ae_ae_of_ae_prod hfactors
  refine ⟨hsections.and hnonneg, ?_⟩
  have hmass : (∫ z, total n f z ∂ν) = 1 := by
    calc
      (∫ z, total n f z ∂ν) =
          ∫ p, profile f p.1 p.2 ∂ν.prod (πN n) :=
        (integral_prod _ hprod).symm
      _ = 1 :=
        (integral_map hp.2.2.measurable.aemeasurable
          hraw.1.aestronglyMeasurable).symm.trans hraw.2.1
  have hint : Integrable (total n f) ν := by
    by_contra h
    exact one_ne_zero (hmass.symm.trans (integral_undef h))
  have htotal : 0 ≤ᵐ[ν] total n f := by
    filter_upwards [hnonneg] with z hz
    change 0 ≤ ∫ x, profile f z x ∂πN n
    apply integral_nonneg_of_ae
    filter_upwards [hz] with x hx
    change 0 ≤ ∏ i, f (affineTest z x i)
    exact Finset.prod_nonneg fun i _ => hx i
  rw [← ofReal_integral_eq_lintegral_ofReal hint htotal, hmass,
    ENNReal.ofReal_one]

end Landau
