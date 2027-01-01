-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MollAssembly
public import Landau.TraceProof
public import Landau.TicketComplete
public import Landau.FactorizationProof
public import Landau.TensorProof
public import Landau.SampleGaussian
public import Landau.SampleProof
public import Landau.DualityProof
public import Landau.MasterConsequences
public import Landau.MarkReduction

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem master_bound_one (γ : ℝ) : 1 ≤ masterBound γ := by
  have h := Peel.combined_positive Cabs_pos Peel.projection_positive.le
  unfold masterBound masterConstant
  exact le_add_of_nonneg_left (add_nonneg (mul_nonneg Cabs_pos.le (by positivity)) h.le)

/-- Proposition 3.2. Given the round inequalities and the projection law,
the conditional factors are constructed in Factorization.density_chain. -/
theorem master_static
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (s7 : UnitSphere.Sobolev) (rows : RowPowerSobolev)
    (proj : Peel.ProjectionLaw)
    {γ : ℝ} (hγ : -4 ≤ γ) (hg : γ ≤ 0) : Master γ (masterBound γ) := by
  obtain ⟨hC,hm⟩ := maxwell_lsi be ber pcr sob
  have h := Peel.combined_positive hC Peel.projection_positive.le
  exact master_reduction hC hm hg h
    (Peel.smooth_master proj Factorization.density_chain hC hm (seven_log s7 rows) hγ hg)

/-- Theorem 3.3, including all polynomial and exponential variants. -/
theorem uniform_static
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (s7 : UnitSphere.Sobolev) (rows : RowPowerSobolev)
    (proj : Peel.ProjectionLaw)
    {γ : ℝ} (hγ : -4 ≤ γ) (hg : γ ≤ 0) : StaticN γ :=
  static_of_master (zero_lt_one.trans_le (master_bound_one γ))
    (master_static be ber pcr sob s7 rows proj hγ hg)

/-- Theorem 3.4 and Corollary 5.7. -/
theorem continuum_static_rates
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (s7 : UnitSphere.Sobolev) (rows : RowPowerSobolev)
    (proj : Peel.ProjectionLaw)
    {γ : ℝ} (hγ : -4 ≤ γ) (hg : γ ≤ 0) :
    StaticNL γ ∧
    (γ < 0 →
      (∀ l, 2+|γ| < l → AlgebraicNL γ l ((l-2-|γ|)/|γ|)) ∧
      (∀ l, 2 < l → UniformNL γ l) ∧
      (∀ β a, 0 < β → β ≤ 2 → 0 < a → StretchedNL γ a β (β/(β+|γ|)))) :=
  (continuum_of_master be ber pcr sob
    Duality.relative_duality Sample.sampling (Sample.gaussian_coordinates Isotropic.polar_coordinates)
    Tensor.weak_product (TraceL2.sobolev_slices Mollify.approximation) Isotropic.polar_coordinates hγ hg
    (master_bound_one γ) (master_static be ber pcr sob s7 rows proj hγ hg)).2

/-- Theorem 5.4, for all moderately soft potentials including Maxwell. -/
theorem moderate_landau_rates
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (s7 : UnitSphere.Sobolev) (rows : RowPowerSobolev)
    (proj : Peel.ProjectionLaw)
    (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory)
    {γ : ℝ} (hγ : -2 ≤ γ) (hg : γ ≤ 0) :
    ModerateExp γ ∧ (γ < 0 → ∀ k, 1+|γ|/2 < k → ModeratePower γ k) :=
  moderate_of_master be ber pcr sob fr theory hγ hg
    (fun _ => ⟨_,master_bound_one γ,
      master_static be ber pcr sob s7 rows proj (by linarith) hg⟩)

end Landau
