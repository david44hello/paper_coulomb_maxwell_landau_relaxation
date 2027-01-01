-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.StaticFoundation
public import Landau.ThermalInvariance

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Theorem 2.1 and Corollary 3.1 from the simple-eigenvalue formula,
Green's identity and the logarithmic Sobolev, Poincaré and Sobolev inequalities
on round spheres. The translated version uses the graph for the actual measure. -/
theorem maxwell_shells
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev) :
    0 < Cabs ∧ MaxwellLSI Cabs ∧
      (∀ n : ℕ, 4 ≤ n → ∀ (u : V) (T : ℝ), 0 < T → ∀ F : Field n,
        Density (hotLaw n u T) F →
        hotEntropy (hotLaw n u T) F ≤ ENNReal.ofReal Cabs * zeroProduction (hotLaw n u T) F) ∧
      ∀ γ : ℝ, γ ≤ 0 → Unconditional Cabs γ := by
  obtain ⟨hc,hm⟩ := maxwell_lsi be ber pcr sob
  exact ⟨hc,hm,fun _ hn u _ hT _ hf => hot_maxwell hm hn u hT hf,
    fun _ => unconditional_mlsi be ber pcr sob⟩

end Landau
