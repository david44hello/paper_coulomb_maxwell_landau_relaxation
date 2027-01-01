-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SupportAssembly
public import Landau.MaxwellFlow
public import Landau.LinearPropagation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Lemma 4.1. The two limits and the singular generator hold for the
same regularization and graph. The entropy argument works directly on
the limiting symmetric semigroup. -/
theorem landau_semigroup (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory)
    {γ : ℝ} (hγ : -3 ≤ γ) (hg : γ ≤ 0) : SemigroupResult γ := by
  refine ⟨evolution_law theory (TimeStep.trotter_kato theory) γ,?_⟩
  intro n _
  exact ⟨monotone_limit n (by linarith) hg,
    realize theory (TimeStep.trotter_kato theory n) (EnergyProof.monotone_generation theory (ClosureForm.representation fr)) hγ hg (ClosureForm.regularization fr (FormSlope.generator theory) n γ)⟩

theorem drift_pointwise {n : ℕ} (γ : ℝ) (φ : ℝ → ℝ) (_hφ : ContDiff ℝ 2 φ) :
    ∀ᵐ x ∂πN n, Tendsto (fun ε => drift γ ε φ x) (𝓝[>] (0:ℝ)) (𝓝 (drift γ 0 φ x)) := by
  filter_upwards [drift_ae_continuousAt_zero γ φ (fun i j h => shell_distinct i j h)] with x hx
  exact hx.tendsto.mono_left nhdsWithin_le_nhds

/-- Proposition 4.2(a) and Proposition 4.3, with the generator estimate
valid pointwise prior to taking the limit. -/
theorem moderate_propagation (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory)
    {γ : ℝ} (hγ : -2 ≤ γ) (hg : γ ≤ 0) :
    (∀ k, 1 < k → ModerateMoment γ k) ∧ GaussianDrift γ ∧ GaussianMoment γ ∧
      ∀ n : ℕ, 2 ≤ n → ∀ ε ∈ Ioc (0:ℝ) 1, ∀ P : Flow n,
        Generated (regularForm γ ε) P →
        hasGenerator P (radial (fun s => exp (aStar*s)))
          (drift γ ε (fun s => exp (aStar*s))) := by
  have hs := landau_semigroup fr theory (by linarith) hg
  obtain ⟨hD,hM⟩ := propagate_gaussian hγ hg hs
  refine ⟨fun _ hk => moderate_moments hγ hg hk hs,hD,hM,?_⟩
  intro n _ ε he P hp
  exact ClosureForm.core_generator (FormSlope.generator theory) γ he.1 hp (by fun_prop)

end Landau
