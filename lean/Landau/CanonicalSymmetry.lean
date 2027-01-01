-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SemigroupProof

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ} {γ : ℝ}

/-- Exchangeability is preserved for arbitrary integrable representatives. -/
theorem canonical_symmetry (theory : MarkovTheory) (tk : TrotterKato n)
    {S : Flow n} (hs : Canonical γ S) {f : Field n} (hf : Integrable f (πN n))
    (hsym : Symmetric (πN n) f) {t : ℝ} (ht : 0 ≤ t) :
    Symmetric (πN n) (S t f) := by
  intro e
  have hgen : Generated (form γ) S := hs
  exact (symmetry_flow (markov_unique theory tk) hs e t ht f hf).symm.trans
    (hgen.respects t ht _ f (hsym e))

theorem canonical_limits (fr : ClosureForm.FormRepresentation) (theory : MarkovTheory)
    (hγ : -3 ≤ γ) (hg : γ ≤ 0) (hn : 1 ≤ n)
    {S : Flow n} (hs : Canonical γ S) : regularLimits γ S := by
  obtain ⟨U,hu,hl⟩ := ((landau_semigroup fr theory hγ hg).2 n hn).2.1
  exact transfer_limit (markov_unique theory (TimeStep.trotter_kato theory n)) hu hs hl

end Landau
