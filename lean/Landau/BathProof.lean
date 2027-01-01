-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathEntropy
public import Landau.BathKernel
public import Landau.BathPairAlgebra
public import Landau.BathSumIntegral
public import Landau.BathInverse
public import Landau.BathInnerEstimate
public import Landau.BathPointwise
public import Landau.BathNormalize
public import Landau.BathTails
public import Landau.BathNLContradiction

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

theorem kinetic_bound (hγ : -3 ≤ γ) (hg : γ ≤ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℝ, 2 ≤ R →
      nlD γ (sample R) ≤ ENNReal.ofReal (B * R^γ) := by
  obtain ⟨C,hc,hC⟩ := inverse_integral
  let I := ∫ w : V, gas (1/2) w * (7+C+2*‖w‖^2) * ‖w‖^2
  let B := 1+|I|
  have hB : 0 < B := by unfold B; positivity
  refine ⟨16*B,by positivity,?_⟩
  intro R hr
  have hR : 0 < R := by linarith
  have h₁ := kernel_bound (γ := γ) (show 0 < 7+C by positivity) hr
    (avg_kernel hγ hg hr hc hC)
  have h₂ := h₁.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (show I ≤ B from (le_abs_self I).trans
      (le_add_of_nonneg_left zero_le_one)) (Real.rpow_nonneg hR.le _)))
  have hF : 0 < fraction R := (fraction_bounds hr).1
  refine le_trans (iInf_le (fun g : {g : V → V // WeakRoot (sample R) g} =>
      nlCost γ (sample R) g.val) ⟨_,weak_sample hr⟩) ?_
  unfold nlCost
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (pair_growth hγ hg hr hB))
  exact symmetric_integral (K := kernel γ R)
    (Q := fun z => pairWeight γ (z.1-z.2) * ENNReal.ofReal
      (‖cross (z.1-z.2) (√(sample R z.2) • slope R z.1 -
        √(sample R z.1) • slope R z.2)‖^2))
    (kernel_meas γ R) (by positivity) (by positivity) h₂ (mixed_pointwise hr hγ hg)

/-- Remark 3.5(b), nonlinear assertion. Two Gaussian temperatures
give an obstruction for every strictly smaller power. -/
theorem nonlinear_optimal (hγ : -3 ≤ γ) (hg : γ ≤ 0) :
    ∀ β C : ℝ, β < |γ|/2 → 0 < C → ¬ NLPower γ β C := by
  obtain ⟨B,hB,hb⟩ := kinetic_bound hγ hg
  obtain ⟨D,hD,ht⟩ := sample_tails
  intro β C hβ hc
  rw [abs_of_nonpos hg] at hβ
  refine violates_bound hβ hc hB hD ?_ hb ht
  filter_upwards [eventually_ge_atTop (2 : ℝ),entropy_floor] with R hr hfloor
  exact ⟨sample_normalized hr,hfloor (sample_normalized hr)⟩

end Bath

end Landau
