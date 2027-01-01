-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.EntropySlope
public import Landau.PositiveApprox
public import Landau.MarkovUnique
public import Landau.EvolutionProof
public import Landau.StaticFoundation
public import Landau.Dynamics

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {F : Field n}

/-- First approach the zero set by mixing a small constant into the data,
then allow unbounded data. Both limits use the L¹ contraction of the flow. -/
theorem entropy_l2 (theory : MarkovTheory) (hs : Generated Q S)
    (hd : Density (πN n) F) (hh : FiniteH (πN n) F) (hm : MemLp F 2 (πN n)) :
    entropyLawAt Q S F := by
  obtain ⟨G,hG,hL,hE⟩ := positive_approximation hd hh hm
  exact entropy_transfer (A := fun _ => Q) (U := fun _ => S)
    (measurable_rate n) (fun _ => hs) hs (fixed_lower (generated_lsc hs))
    (fun k => ⟨(hG k).1,(hG k).2.1,(hG k).2.2.1⟩) hd hE
    (fun _ ht => initial_pass hs (fun k => (hG k).1) hd hL ht)
    (fun k => entropy_positive theory hs (hG k).1 (hG k).2.1 (hG k).2.2.1 (hG k).2.2.2)

theorem entropy_full (theory : MarkovTheory) (hs : Generated Q S)
    (hd : Density (πN n) F) (hh : FiniteH (πN n) F) : entropyLawAt Q S F := by
  obtain ⟨G,hG,hL,hE⟩ := bounded_approximation hd hh
  exact entropy_transfer (A := fun _ => Q) (U := fun _ => S)
    (measurable_rate n) (fun _ => hs) hs (fixed_lower (generated_lsc hs)) hG hd hE
    (fun _ ht => initial_pass hs (fun k => (hG k).1) hd hL ht)
    (fun k => entropy_l2 theory hs (hG k).1 (hG k).2.1 (hG k).2.2)

/-- All-interval law and conservation for any semigroup of the specified
form. Existence is a separate conclusion of the construction. -/
theorem evolution_law (theory : MarkovTheory) (tk : ∀ n, TrotterKato n)
    (γ : ℝ) : EvolutionLaw γ := by
  apply flow_entropy_core
  · intro m _ U hu
    exact symmetry_flow (markov_unique theory (tk m)) hu
  · intro m _ U hu f hd hh t ht
    have he := entropy_full theory (show Generated (form γ) U from hu) hd hh t ht
    have hf := (propagated_finite hu hd hh ht.le).1
    unfold entropy at he
    simp only [rate_singular,ite_eq_left hf,ite_eq_left hh] at he
    exact he

theorem exponential_maxwell
    (be : RoundBakryEmery)
    (ber : RowBakryEmery) (pcr : RowPoincare) (sob : RowSobolev)
    (theory : MarkovTheory) (tk : ∀ n, TrotterKato n) : MaxwellRate Cabs :=
  maxwell_rate Cabs_pos (maxwell_lsi be ber pcr sob).2
    (evolution_law theory tk 0)

end Landau
