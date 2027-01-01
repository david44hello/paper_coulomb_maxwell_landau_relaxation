-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpCost
public import Landau.SharpHighEntropy
public import Landau.SharpHitMass
public import Landau.SharpScarcity
public import Landau.SharpFailure
public import Landau.MarkCutExists

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

/-- Optimality on finite shells, also for symmetric smooth positive densities.
Given the sphere projection law, localize a root in a fixed-width energy
window and mix its symmetrized square with equal mass of the uniform law. -/
theorem finite_sharp (proj : Peel.ProjectionLaw) (hg : γ ≤ 0) : FiniteSharp γ := by
  obtain ⟨ψ,hc⟩ := mark_cut_exists zero_lt_one
  refine ⟨50000 * exp 20 * (1/16:ℝ)^(γ/2),1/16,by positivity,by norm_num,?_⟩
  filter_upwards [rare_hits proj, eventually_ge_atTop 100] with n hr hn
  have hN : 100 ≤ Count n := by unfold Count; norm_cast; omega
  obtain ⟨hz,harea⟩ := window_control proj hN hc
  obtain ⟨hs,ho⟩ := cap_smooth hc n
  obtain ⟨hu,hmass⟩ := scaled_root_data hs hz
  obtain ⟨hsm,hpos,hgood⟩ := mix_data hu hmass
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨_,hsm,hpos,hgood,hit_entropy hgood hN hr
    (mixture_mass hu hmass ?_),normalized_cost hc hN hg hz harea⟩
  intro x hx
  rw [scaleRoot, ho x hx, mul_zero]

/-- Remark 3.5(a) and the finite-particle assertion in 3.5(b).
Given the sphere projection law, take L equal to 21 times the particle count.
Both remainders vanish along this choice of L. -/
theorem finite_optimal (proj : Peel.ProjectionLaw) (hg : γ ≤ 0) :
    FiniteSharp γ ∧ ∀ β C : ℝ, β < |γ|/2 → 0 < C →
      ¬ MasterPower γ β C ∧
      ¬ (∀ m : ℕ, 4 ≤ m → ∀ F : Field m, Good F →
        entropy F ≤ ENNReal.ofReal (C*(Count m)^β) * production γ F) := by
  have hs := finite_sharp proj hg
  refine ⟨hs,?_⟩
  intro β C hb hc
  rw [abs_of_nonpos hg] at hb
  exact finite_power_obstruction hs hc hb

end Sharp

end Landau
