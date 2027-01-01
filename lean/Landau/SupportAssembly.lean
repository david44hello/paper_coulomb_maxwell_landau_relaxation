-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FluxAssembly
public import Landau.CoreApproxEnergy
public import Landau.CoreTangentExtend
public import Landau.CorePairCost
public import Landau.CorePairBound
public import Landau.CorePolyApprox
public import Landau.CoreRadialBase
public import Landau.CoreRadialFlux
public import Landau.CorePureCompare
public import Landau.CoreEnergyBound
public import Landau.RadialOperator

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞} {γ ε : ℝ}

private theorem radial_graph {φ : ℝ → ℝ} (hc : ContDiff ℝ 2 φ) :
    InGraph (radial (n := n) φ) (rotation (radial φ)) := by
  obtain ⟨ψ,hψ⟩ := approximate hc (show 0 < 3 * Count n from mul_pos (by norm_num) (count_pos n))
  obtain ⟨hs,ht⟩ := radial_seq hc hψ
  have hv := radial_flux_seq hc hψ
  exact ⟨shell_bounded (radial_smooth hc).continuous 2,
    fun i j => (hv i j).1,fun k => radial (ψ k),hs,ht,fun i j => (hv i j).2⟩

private theorem smooth_test (γ : ℝ) (he : 0 < ε) {f g : Field n}
    (hf : ContDiff ℝ 2 f)
    (hw : weakSquare pairDirection (softCoeff γ ε) (Count n/4) (pairFactor n) f g)
    (v : Field n) (hv : ContDiff ℝ ∞ v) :
    (ClosureForm.pure γ ε f).toReal ≤ (ClosureForm.pure γ ε v).toReal +
      2 * (∫ x, g x * (v x - f x) ∂πN n) := by
  have hd := collision_data n γ he
  have hf' : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hv' : ContDiff ℝ 1 v := hv.of_le (by simp)
  rw [(core_pairing γ he hf' (interaction_cost hd hf')).1,
    (core_pairing γ he hv' (interaction_cost hd hv')).1]
  exact supporting _ _ (div_pos (count_pos n) (by norm_num)) (pair_factor_pos n)
    hf' hv hw (interaction_minorant hd hf' hv')

theorem core_generator (hgen : FormGenerator) (γ : ℝ) (he : 0 < ε)
    {S : Flow n} (hs : Generated (regularForm γ ε) S) {φ : ℝ → ℝ} (hc : ContDiff ℝ 2 φ) :
    hasGenerator S (radial φ) (drift γ ε φ) := by
  have hn := radial_graph (n := n) hc
  have hd := collision_data n γ he
  have hf := radial_smooth (n := n) hc
  have hw := EnergyProof.action hd hf (Count n/4) (pairFactor n)
    (fun _ hu => EnergyProof.summand hd (first_skew n) hf hu)
  rw [square_radial hc] at hw
  have hpair := core_pairing γ he (hf.of_le (show (1 : WithTop ℕ∞) ≤ 2 by norm_num))
    (interaction_cost hd (hf.of_le (by norm_num)))
  have hsame := core_identify γ he hn rfl
  have hg := shell_bounded hw.1 2
  refine hgen n _ S hs _ _ hn.1 hg (hsame.trans_ne hpair.2) ?_
  intro v hv hfin
  rw [regular_relaxation γ he v hv] at hfin ⊢
  rw [hsame]
  exact extend_support _ (recovery (nearby _)) hn.1 hg _ (smooth_test γ he hf hw) v hv hfin

theorem regularization (rep : FormRepresentation) (gen : FormGenerator) (n : ℕ) (γ : ℝ) :
    RegularFamily n γ := by
  intro ε he
  obtain ⟨S,hS⟩ := regular_generated rep n γ he.1
  refine ⟨⟨S,hS,fun _ h => core_generator gen γ he.1 hS h⟩,?_⟩
  exact fun δ _ => relax_generate rep (pre_energy n γ he.1 δ)

end ClosureForm

end Landau
