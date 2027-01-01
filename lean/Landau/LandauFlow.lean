-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ProductionTime
public import Landau.CanonicalSymmetry

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Lemma 4.1. In addition to existence, convergence and entropy dissipation,
every canonical semigroup preserves exchangeability and the mass of
integrable data. The regularized generator is identified on every C²
radial profile and its drift converges almost everywhere. -/
theorem landau_flow (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory)
    {γ : ℝ} (hγ : -3 ≤ γ) (hg : γ ≤ 0) :
    SemigroupResult γ ∧ ∀ n : ℕ, 1 ≤ n →
      DirichletEnergy (form (n := n) γ) ∧
      (∀ u : Field n, MemLp u 2 (πN n) → ∀ ε : ℝ≥0∞, 0 < ε →
        ∃ v : Field n, MemLp v 2 (πN n) ∧ form γ v ≠ ⊤ ∧ eLpNorm (v-u) 2 (πN n) < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ P : Flow n, Generated (regularForm γ ε) P →
        ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → hasGenerator P (radial φ) (drift γ ε φ)) ∧
      (∀ S : Flow n, Canonical γ S → regularLimits γ S ∧
        ∀ f : Field n, Integrable f (πN n) → ∀ t, 0 ≤ t →
          (Symmetric (πN n) f → Symmetric (πN n) (S t f)) ∧
          ((∫ x, S t f x ∂πN n) = ∫ x, f x ∂πN n)) ∧
      (∀ S : Flow n, Canonical γ S → ∀ F : Field n, Density (πN n) F → FiniteH (πN n) F →
        Measurable (fun t : ℝ => production γ (S (max t 0) F))) ∧
      (∀ φ : ℝ → ℝ, ContDiffOn ℝ 2 φ (Ici 0) →
        ∃ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ ∧ EqOn ψ φ (Ici 0) ∧
          EqOn (deriv ψ) (derivWithin φ (Ici 0)) (Ici 0) ∧
          EqOn (deriv (deriv ψ)) (derivWithin (derivWithin φ (Ici 0)) (Ici 0)) (Ici 0)) ∧
      (∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → ∀ᵐ x ∂πN n, Tendsto (fun ε => drift γ ε φ x)
        (𝓝[>] (0:ℝ)) (𝓝 (drift γ 0 φ x))) := by
  have law := landau_semigroup fr theory hγ hg
  refine ⟨law,?_⟩
  intro n hn
  obtain ⟨S₀,hS₀,_⟩ := (law.2 n hn).2.1
  refine ⟨EnergyProof.energy theory hS₀,FormSlope.dense theory hS₀,fun _ he _ hp _ hc =>
    ClosureForm.core_generator (FormSlope.generator theory) γ he hp hc,?_,
    fun _ hs _ => production_measurable hs,fun _ => HalfProfile.extension,fun φ => drift_pointwise γ φ⟩
  intro S hs
  refine ⟨canonical_limits fr theory hγ hg hn hs,?_⟩
  intro f hf t ht
  exact ⟨fun hm => canonical_symmetry theory (TimeStep.trotter_kato theory n) hs hf hm ht,
    conserved_signed hs hf ht⟩

end Landau
