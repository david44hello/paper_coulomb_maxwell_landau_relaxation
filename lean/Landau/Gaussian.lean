-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.GaussianPair
public import Landau.GaussSum
public import Landau.GaussianFinal
public import Landau.GaussHigh
public import Landau.GaussPair

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem pair_bound {γ ε : ℝ} (hγ : -2 ≤ γ) (hg : γ ≤ 0)
    (he : 0 < ε) (he1 : ε ≤ 1) (v w : V) :
    pairQ γ ε (fun s => exp (aStar*s)) v w ≤ pairEnvelope γ v w := by
  have ordered (u z : V) (hn : ‖z‖ ≤ ‖u‖) :
      pairQ γ ε (fun s => exp (aStar*s)) u z ≤ pairEnvelope γ u z :=
    pair_envelope hn (fun hu hz => gaussian_high hγ hg he he1 hu hz)
      (gaussian_positive_bound hγ hg he hn)
  rcases le_total ‖w‖ ‖v‖ with hw | hv
  · exact ordered v w hw
  · rw [q_symm]
    exact (ordered w v hv).trans (le_of_eq (by unfold pairEnvelope; ring))

/-- Proposition 4.3, both pointwise inequalities with a = 1/2000. -/
theorem gaussian_drift {γ : ℝ} (hγ : -2 ≤ γ) (hg : γ ≤ 0) : GaussianDrift γ := by
  intro n hn ε he x hx
  refine ⟨?_, gaussian_last hγ x⟩
  exact gaussian_average hn (fun i => exponentialPower γ (x i))
    (fun i => hot γ (x i)) (fun i => ‖x i‖^2)
    (fun i j => pairQ γ ε (fun s => exp (aStar*s)) (x i) (x j))
    (fun _ _ => pair_bound hγ hg he.1 he.2 _ _) hx.1
    (fun _ => hot_pos _ _) (fun _ => split_ep hγ hg _)

end Landau
