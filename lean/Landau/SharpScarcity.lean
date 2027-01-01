-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpSizeUpper
public import Landau.SharpRareRate
public import Landau.SharpBandProbability
public import Landau.SharpEventCount
public import Landau.SharpAreaCompare
public import Landau.SharpBandLower
public import Landau.BlockTest

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

theorem rare_hits (proj : Peel.ProjectionLaw) :
    ∀ᶠ n : ℕ in atTop, scarce (hit n) (1/4) := by
  obtain ⟨C,_,hc⟩ := small_area proj
  filter_upwards [scarcity_limit C, eventually_ge_atTop 100] with n hn hn'
  have hN : 100 ≤ Count n := by unfold Count; norm_cast; omega
  have hp := (band_probability proj (show 4 ≤ n by omega)).trans_le (hc n hN)
  exact (mul_le_mul_of_nonneg_left ((hit_bound n).2.1.trans
    (mul_le_mul_of_nonneg_left hp (by unfold Count; positivity))) (exp_pos _).le).trans hn

theorem window_control (proj : Peel.ProjectionLaw) (hn : 100 ≤ Count n)
    (hc : MarkCut 1 ψ) :
    0 < normMass (cap ψ n) ∧ area n ≤ 20*exp 20*normMass (cap ψ n) := by
  have hn' : 100 ≤ n+2 := by unfold Count at hn; exact_mod_cast hn
  obtain ⟨hp,ha⟩ := area_ratio proj hn
  have hl := norm_lower proj hn hc
  rw [band_probability proj (by omega : 4 ≤ n)]
  exact ⟨hp.trans_le hl,ha.trans (mul_le_mul_of_nonneg_left hl (by positivity))⟩

end Sharp

end Landau
