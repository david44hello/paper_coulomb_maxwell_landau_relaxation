-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RegularEntropy
public import Landau.ThreeSpheres
public import Landau.RegularVariance
public import Landau.MaxwellProof

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- The spherical inequalities used as analytic inputs are stated on their
respective round spheres. The two remaining geometric steps are projection
onto the covariance and the vector-field calculation. -/
theorem maxwell_tower
    (be : RoundBakryEmery) (pc : RoundPoincare)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (projection : Projected) (field : HardyField) :
    BaseEstimates ∧ Hardy ∧ Gap ∧ Collinear ∧ MaxwellLSI Cabs ∧
      ∀ γ : ℝ, γ ≤ 0 → Unconditional Cabs γ := by
  have hv := regular_variance pcr supported_rows (smooth_averages (@rowLaw_isometry)) three_spheres
  have he := regular_entropy ber sob three_spheres orthogonal_energy
  obtain ⟨hb,hh,hg,hc,hm⟩ := maxwell_of_fibers be pc projection field hv he
  exact ⟨hb,hh,hg,hc,hm,fun _ hγ => soft_of_maxwell Cabs_pos hm hγ⟩

end Landau
