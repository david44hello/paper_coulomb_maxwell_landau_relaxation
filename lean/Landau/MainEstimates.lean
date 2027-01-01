-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.InitialEntropy
public import Landau.SevenScaled
public import Landau.ThermalInvariance
public import Landau.MasterProof

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- The seven-particle logarithmic estimate and its consequence after
normalizing an affine sphere of positive internal energy. -/
theorem seven_particle
    (s7 : UnitSphere.Sobolev) (rows : RowPowerSobolev) :
    Seven 39 1860 ∧
      (∀ (u : V) (F : Field 5) (e d γ : ℝ), 0 < e → 0 ≤ d →
        Density (hotLaw 5 u (e/21)) F →
        ENNReal.ofReal ((2*e)^(-(|γ|/2))) * zeroProduction (hotLaw 5 u (e/21)) F ≤ ENNReal.ofReal d →
        7 * hotEntropy (hotLaw 5 u (e/21)) F ≤ ENNReal.ofReal
          (39*d + |γ| * 39/2 * log (2*e+1) + 1860 + 39 * log 2)) ∧
      ∀ (F : Field 5), Density (πN 5) F → ∀ e d γ : ℝ, 0 < e → 0 ≤ d →
        ENNReal.ofReal ((2*e)^(-(|γ|/2))) * production 0 F ≤ ENNReal.ofReal d →
        7 * entropy F ≤ ENNReal.ofReal
          (39*d + |γ| * 39/2 * log (2*e+1) + 1860 + 39 * log 2) :=
  ⟨seven_log s7 rows,
    fun u _ _ _ _ he hd hf hp => hot_seven (by norm_num) (seven_log s7 rows)
      u he hd hf hp, fun F hf _ _ _ => seven_scaled s7 rows F hf⟩

/-- The nonlinear static result, the conditional rates, and their Coulomb
specialization with the numerical comparison in Corollary 5.7. -/
theorem continuum_results
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (s7 : UnitSphere.Sobolev) (rows : RowPowerSobolev) (proj : Peel.ProjectionLaw)
    {γ : ℝ} (hγ : -4 ≤ γ) (hg : γ ≤ 0) :
    (∀ f, InitialDissipation γ f → NLcurve γ f ∧ AntitoneOn (fun t => extendedH (f t)) (Ici 0)) ∧
    StaticNL γ ∧
    (γ < 0 →
      (∀ l, 2+|γ| < l → AlgebraicNL γ l ((l-2-|γ|)/|γ|)) ∧
      (∀ l, 2 < l → UniformNL γ l) ∧
      (∀ β a, 0 < β → β ≤ 2 → 0 < a → StretchedNL γ a β (β/(β+|γ|)))) ∧
    (∀ l : ℝ, 5 < l → AlgebraicNL (-3) l ((l-5)/3) ∧
      (l-5)/3 - (2*l^2-25*l+57)/(9*(l-2)) = (l^2+4*l-27)/(9*(l-2)) ∧
      (2*l^2-25*l+57)/(9*(l-2)) < (l-5)/3) ∧
    (∀ β a, 0 < β → β ≤ 2 → 0 < a → StretchedNL (-3) a β (β/(3+β))) := by
  have general := continuum_static_rates be ber pcr sob s7 rows proj hγ hg
  have special := nonlinear_coulomb (continuum_static_rates be ber pcr sob
    s7 rows proj (by norm_num) (by norm_num)).1
  exact ⟨fun _ => initial_dissipation,general.1,general.2,fun l hl => ⟨(special.1 l hl).1,cdh_comparison hl⟩,special.2⟩

end Landau
