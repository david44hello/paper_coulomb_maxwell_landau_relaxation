-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftRegularBound
public import Landau.RegularRecovery
public import Landau.SoftDriftContinuous
public import Landau.SoftNormLimit
public import Landau.SoftFluxBridge
public import Landau.RadialSmooth

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

variable {A B b : ℝ}

theorem graph_to_density (hg : γ ≤ 0) (hb : 0 < b) (h : graphEstimate γ k A B b) :
    driftBound γ k A B b := by
  intro n hn φ hφ ε he F hf d hd
  obtain ⟨g,hg',hcost⟩ := graph_cost hg hd he.1
  obtain ⟨hf2,hg2,u,hu,conv,dr⟩ := hg'
  have hconv (v : Field n) (hv : Continuous v) :
      Tendsto (fun k => ∫ x, u k x ^ 2 * v x ∂πN n)
        atTop (𝓝 (∫ x, F x * v x ∂πN n)) := by
    have heq : (∫ x, F x * v x ∂πN n) = ∫ x, (√(F x))^2 * v x ∂πN n := by
      apply integral_congr_ae
      filter_upwards [hf.nonneg] with x hx
      rw [Real.sq_sqrt hx]
    rw [heq]
    exact sq_test_convergence u hu hf2 conv hv
  have hmass := hconv (fun _ => 1) continuous_const
  simp only [mul_one,hf.mass] at hmass
  have hrad := hconv (radial φ) (radial_smooth hφ.1).continuous
  have hdrift := hconv (drift γ ε φ) (drift_continuous γ he.1 hφ.1)
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcost
  have hc := (ENNReal.tendsto_toReal hfin).comp (regular_cost_convergence he.1 γ u hu hg2 dr)
  have hlim := le_of_tendsto_of_tendsto hdrift
    (((hmass.const_mul A).add (hrad.const_mul B)).add (hc.const_mul b))
    (Eventually.of_forall fun j => h n hn φ hφ ε he _ (hu j))
  rw [mul_one] at hlim
  exact hlim.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost).trans_eq (ENNReal.toReal_ofReal hd.1)) hb.le))

theorem density_to_flow (h : driftBound γ k A B b)
    (hn : 2 ≤ n) {S : Flow n} (hr : radialLimit γ S)
    (hφ : testPower k φ) {F : Field n} (hf : Density (πN n) F)
    (h2 : MemLp F 2 (πN n)) {d : ℝ} (hd : atCost γ F d) :
    pairing F (drift γ 0 φ) ≤ A + B * pairing F (radial φ) + b*d := by
  obtain ⟨hgen,hlim⟩ := hr φ hφ.1
  have ht := test_pairing_limit h2 hgen.2.1 (fun ε => drift γ ε φ)
    (fun ε he => shell_bounded (drift_continuous γ he hφ.1) _) hlim
  apply le_of_tendsto ht
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε he
  exact h n hn φ hφ ε he F hf d hd

end Soft

end Landau
