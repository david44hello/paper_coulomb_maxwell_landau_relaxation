-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.DynamicMaxwell
public import Landau.ModeratePoly
public import Landau.ModerateGaussian
public import Landau.ZeroMaxwell
public import Landau.Coulomb
public import Landau.ExpPoint

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Theorem 5.3 assuming Theorem 2.1 and the propagation and entropy clauses of Lemma 4.1. -/
theorem maxwell_rate {C : ℝ} (hc : 0 < C) (hl : MaxwellLSI C) (law : EvolutionLaw 0) :
    MaxwellRate C := by
  intro n hn F hev hd hf t ht
  have hn' : 1 ≤ n := by omega
  exact maxwell_trajectory hn hc hl (law.density hn' F hev hd hf)
    (law.entropyLaw hn' F hev hd hf) ht

/-- Theorem 5.4 with the indicated entropy and moment estimates as inputs. -/
theorem moderately_soft {γ : ℝ} (hg : -2 ≤ γ) (hg' : γ ≤ 0)
    (law : EvolutionLaw γ)
    (maxwell : γ = 0 → ∃ C : ℝ, 0 < C ∧ MaxwellLSI C)
    (static : γ < 0 → StaticN γ)
    (moments : γ < 0 → ∀ k, 1 < k → ModerateMoment γ k)
    (gaussian : γ < 0 → GaussianMoment γ) :
    ModerateExp γ ∧ (γ < 0 → ∀ k, 1+|γ|/2 < k → ModeratePower γ k) := by
  constructor
  · rcases hg'.eq_or_lt with hzero | hneg
    · subst γ
      obtain ⟨C,hc,hl⟩ := maxwell rfl
      exact moderate_zero hc (maxwell_rate hc hl law)
    · exact moderate_exp_of_gaussian hneg (static hneg) law (gaussian hneg)
  intro hneg k hk
  exact moderate_power_of_moment hneg hk (static hneg) law
    (moments hneg k (by linarith [abs_nonneg γ]))

/-- Theorem 5.5 under the cited earlier estimates of the paper, including both endpoints. -/
theorem very_soft {α : ℝ} (ha : 0 < α) (ha1 : α ≤ 1)
    (law : EvolutionLaw (-2-α)) (static : StaticN (-2-α))
    (momentLaw : ∀ k, 2 ≤ k → k ≤ kLinear α → VerySoftMoment (-2-α) k) :
    (∀ k, 1 + |(-2-α)|/2 < k → k ≤ kLinear α →
      SoftPower (-2-α) k ((2*k-2-|(-2-α)|)/|(-2-α)|)) ∧
    SoftPower (-2-α) (kLinear α) ((4-2*α)/(α*(2+α))) := by
  have rate (k : ℝ) (hk : 1 + |(-2-α)|/2 < k) (hk' : k ≤ kLinear α) :
      SoftPower (-2-α) k ((2*k-2-|(-2-α)|)/|(-2-α)|) := by
    have h2 : 2 ≤ k := by rw [abs_of_neg (by linarith : -2-α < 0)] at hk; linarith
    exact soft_power_of_moment (by linarith) hk static law (momentLaw k h2 hk')
  obtain ⟨hl,_,he⟩ := exponents_critical ha ha1
  exact ⟨rate, he ▸ rate (kLinear α) hl le_rfl⟩

theorem coulomb {k : ℝ} (hk : 5 < 2*k) (hk' : 2*k ≤ 7)
    (law : EvolutionLaw (-3)) (static : StaticN (-3))
    (mom : VerySoftMoment (-3) k) :
    SoftPower (-3) k ((2*k-5)/3) := by
  have h := soft_power_of_moment (γ := -3) (by norm_num)
    (show 1 + |(-3 : ℝ)|/2 < k by norm_num; linarith) static law mom
  rwa [show (2*k-2-|(-3 : ℝ)|)/|(-3 : ℝ)| = (2*k-5)/3 by norm_num; ring] at h

theorem coulomb_seventh (law : EvolutionLaw (-3)) (static : StaticN (-3))
    (mom : VerySoftMoment (-3) (7/2)) : SoftPower (-3) (7/2) (2/3) := by
  have h := coulomb (by norm_num : (5 : ℝ) < 2*(7/2)) (by norm_num) law static mom
  norm_num at h ⊢
  exact h

end Landau
