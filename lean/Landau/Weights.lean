-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Regularization

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem weight_antitone {γ ε δ : ℝ} (hγ : γ ≤ 0) (h : ε ≤ δ) (v : V) :
    (ENNReal.ofReal (‖v‖^2+δ))^(γ/2) ≤ (ENNReal.ofReal (‖v‖^2+ε))^(γ/2) := by
  rw [show γ / 2 = -(-γ / 2) by ring, ENNReal.rpow_neg, ENNReal.rpow_neg]
  apply ENNReal.inv_le_inv.mpr
  exact ENNReal.rpow_le_rpow
    (ENNReal.ofReal_le_ofReal (add_le_add le_rfl h)) (by linarith)

theorem regular_cost_mono {n : ℕ} {γ ε δ : ℝ} (hγ : γ ≤ 0) (h : ε ≤ δ)
    (g : Flux n) : regularCost γ δ g ≤ regularCost γ ε g := by
  unfold regularCost
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  refine Finset.sum_le_sum fun i _ => ?_
  refine Finset.sum_le_sum fun j _ => ?_
  apply lintegral_mono
  intro x
  exact mul_le_mul_of_nonneg_right (weight_antitone hγ h (x i - x j)) bot_le

theorem regular_form_mono {n : ℕ} {γ ε δ : ℝ} (hγ : γ ≤ 0) (h : ε ≤ δ)
    (f : Field n) : regularForm γ δ f ≤ regularForm γ ε f := by
  unfold regularForm
  refine mul_le_mul_of_nonneg_left ?_ bot_le
  apply iInf_mono
  intro g
  exact regular_cost_mono hγ h g.val

theorem regular_form_bound {n : ℕ} {γ ε : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ ε)
    (f : Field n) : regularForm γ ε f ≤ form γ f := by
  simpa only [regularForm, regularCost, form, cost, pairWeight, add_zero] using
    regular_form_mono hγ he f

end Landau
