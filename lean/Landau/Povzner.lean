-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PowPair
public import Landau.PowHigh
public import Landau.PovznerBridge
public import Landau.PovznerTotal
public import Landau.GaussianPair

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem power_drift {k γ : ℝ} (hk : 1 < k) (hg : -2 ≤ γ) (hg' : γ ≤ 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ (φ : ℝ → ℝ) (d : ℝ), 0 ≤ d → d ≤ 1 →
      (∀ r : ℝ, 0 ≤ r → deriv φ r = k*(d+r)^(k-1) ∧
        deriv (deriv φ) r = k*(k-1)*(d+r)^(k-2)) →
      ∀ (n : ℕ), 2 ≤ n → ∀ ε ∈ Ioc (0:ℝ) 1, ∀ x ∈ shell n,
        drift γ ε φ x ≤ A := by
  obtain ⟨C,hC,up⟩ := power_pair_upper hk hg hg'
  obtain ⟨K,c,hK,hc,neg⟩ := power_pair_negative hk hg hg'
  let s := k + γ/2
  have hs : 0 < s := by unfold s; linarith
  obtain ⟨B,hB,env⟩ := drift_envelope hs hK hc hC
  obtain ⟨A,hA,sum⟩ := summed_drift hs hc hB
  refine ⟨A,hA,?_⟩
  intro φ d hd hd1 hφ n hn ε he x hx
  have ordered (v w : V) (hv : ‖w‖ ≤ ‖v‖) :
      pairQ γ ε φ v w ≤ B*(1+‖v‖^2)^(s/2)*(1+‖w‖^2)^(s/2) -
        c*((1+‖v‖^2)^s*(1-‖w‖^2/12)+(1+‖w‖^2)^s*(1-‖v‖^2/12)) :=
    env _ _ _ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hv 2)
      (up φ d hd hd1 hφ ε he.1 v w hv) (neg φ d hd hd1 hφ ε he v w)
  apply sum n hn (fun i => ‖x i‖^2) (fun i j => pairQ γ ε φ (x i) (x j))
    (fun _ => sq_nonneg _) hx.1
  intro i j
  rcases le_total ‖x j‖ ‖x i‖ with h|h
  · exact ordered _ _ h
  · rw [q_symm]
    exact (ordered _ _ h).trans (le_of_eq (by ring))

end Landau
