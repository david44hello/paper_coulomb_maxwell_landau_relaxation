-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftSetup
public import Landau.SoftRpowCritical
public import Landau.SoftLinearSplit
public import Landau.SoftCriticalSplit

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

theorem linear_step (ha : 0 < α) (ha' : α ≤ 1) (hk : 2 ≤ k) (hl : k ≤ kLinear α) :
    ∃ C : ℝ, 0 < C ∧ stepLaw (-2-α) k (fun T H => C*(1+H)*T) := by
  obtain ⟨σ,Λ,C,_,hc,h⟩ := split_linear ha ha' hk hl
  refine ⟨4*C,by positivity,?_⟩
  intro T ht H hH
  refine ⟨σ,Λ,C,2*C*T,hc.le,by positivity,linear_price hc ht h,?_⟩
  linarith only [mul_pos hc ht]

theorem critical_step (ha : 0 < α) (ha' : α ≤ 1)
    (hk : kLinear α < k) (hl : k ≤ kStar α) :
    ∃ C : ℝ, 0 < C ∧ stepLaw (-2-α) k
      (fun T H => C*(T + H^(α*(k-1)/4)*T^((k-1)/2))) := by
  obtain ⟨σ,q,C,hC,hq,hq',he,h⟩ := split_critical ha ha' hk hl
  have hk' := (critical_indices ha ha' hk hl).1
  obtain ⟨D,hD,ht⟩ := choose_scale ha ha' hk' hq hq' he hC
  refine ⟨D,hD,?_⟩
  intro T hT H hH
  obtain ⟨R,Λ,hR,hΛ,hr,hf⟩ := ht T H hT hH
  have hbase := critical_cost (γ := -2-α) (σ := σ) hC hT hΛ hr
    (fun φ hφ ε he' => h φ hφ ε he' Λ R hΛ hR)
  exact ⟨_,_,_,_,by positivity,by positivity,hbase,hf⟩

end Soft

end Landau
