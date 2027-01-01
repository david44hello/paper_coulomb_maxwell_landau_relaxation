-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ProductTransfer
public import Landau.CanonicalSymmetry
public import Landau.Static
public import Landau.NonlinearRates

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Conditional on Proposition 3.2, the product argument proves the nonlinear
static inequality and all the decay estimates for nonlinear solutions. -/
theorem continuum_of_master
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (kl : VariationalKL) (ll : SampleLLN) (nc : NormalCoordinates)
    (tr : TensorRule) (ss : SobolevSlices) (pol : PolarCoordinates)
    {γ C : ℝ} (hγ : -4 ≤ γ) (hg : γ ≤ 0) (hc : 1 ≤ C) (hm : Master γ C) :
    StaticN γ ∧ StaticNL γ ∧
    (γ < 0 →
      (∀ l, 2+|γ| < l → AlgebraicNL γ l ((l-2-|γ|)/|γ|)) ∧
      (∀ l, 2 < l → UniformNL γ l) ∧
      (∀ β a, 0 < β → β ≤ 2 → 0 < a → StretchedNL γ a β (β/(β+|γ|)))) := by
  have hbase := unconditional_mlsi be ber pcr sob hg
  have he := nonlinear_from_master kl ll nc tr ss pol hγ hg Cabs_pos hbase hc hm
  exact ⟨static_of_master (by linarith : 0 < C) hm, he, fun h => nonlinear_rates h he⟩

theorem moderate_of_master
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory)
    {γ : ℝ} (hγ : -2 ≤ γ) (hg : γ ≤ 0)
    (master : γ < 0 → ∃ C, 1 ≤ C ∧ Master γ C) :
    ModerateExp γ ∧ (γ < 0 → ∀ k, 1+|γ|/2 < k → ModeratePower γ k) := by
  obtain ⟨hp,_,he,_⟩ := moderate_propagation fr theory hγ hg
  refine moderately_soft hγ hg (evolution_law theory (TimeStep.trotter_kato theory) γ)
    (fun _ => ⟨Cabs,maxwell_lsi be ber pcr sob⟩) ?_ (fun _ => hp) (fun _ => he)
  intro hneg
  obtain ⟨C,hc,hm⟩ := master hneg
  exact static_of_master (by linarith : 0 < C) hm

end Landau
