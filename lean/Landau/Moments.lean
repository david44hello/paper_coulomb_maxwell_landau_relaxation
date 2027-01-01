-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Propagate
public import Landau.WeightedAction
public import Landau.LiftAction
public import Landau.TestGaussian
public import Landau.Gaussian

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

/-- A bound on a nonnegative bounded test function's generator propagates
both the observable and the same observable weighted by entropy. -/
theorem drift_transfer (S : Flow n) {γ : ℝ} (hs : Canonical γ S)
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) {v g : Field n}
    (hgen : hasGenerator S v g) (hw : MemLp v ⊤ (πN n))
    (hn : (0 : Field n) ≤ᵐ[πN n] v)
    (hbound : ∀ᵐ x ∂πN n, g x ≤ b - c * v x)
    {F : Field n} (hg : Good F) {t : ℝ} (ht : 0 ≤ t) (hgt : Good (S t F)) :
    pairing (S t F) v ≤ pairing F v + actionBound b c t ∧
    weighted (S t F) v ≤ weighted F v + actionBound b c t * h (πN n) F := by
  have test := extend_action hs hw (bounded_test hs hb hc hgen hn hbound)
  have hu := test F (density_integrable hg.1) hg.1.nonneg t ht
  rw [hg.1.mass,mul_one] at hu
  obtain ⟨hi,hp,_⟩ := eta_data hg.1 hg.2.2
  exact ⟨hu,weighted_pair hs hw hn hg (test _ hi hp) ht hgt⟩

/-- Proposition 4.3 from the entropy and radial conclusions of Lemma 4.1. -/
theorem propagate_gaussian {γ : ℝ} (hγ : -2 ≤ γ) (hg : γ ≤ 0)
    (hl : SemigroupResult γ) : GaussianDrift γ ∧ GaussianMoment γ := by
  have hpt := gaussian_drift hγ hg
  refine ⟨hpt,?_⟩
  intro m hm F hev hF t ht
  have hn : 1 ≤ m := by omega
  have htF := hl.1.symm hn F hev hF t ht
  obtain ⟨S,hs,he⟩ := hev
  have hr := (hl.2 m hn).2.2 S hs
  obtain ⟨hgen,hbound,hw,hp⟩ := exponential_test hpt hm hr
  have heq := he t ht
  rw [heq] at htF ⊢
  have h := drift_transfer S hs (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num [aStar] : 0 ≤ aStar / 10) hgen hw hp hbound hF ht htF
  rw [exponential_pair hF,exponential_pair htF,
    show actionBound 2 (aStar/10) t = 20/aStar by norm_num [actionBound,aStar]] at h
  exact h

end Landau
