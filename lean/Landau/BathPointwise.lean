-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BathBasic
public import Landau.BathCoefficient
public import Landau.BathSlopeBound

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Bath

variable {γ β R L s p : ℝ} {f : V → ℝ}

private lemma mixed_term (hr : 2 ≤ R) (hγ : -3 ≤ γ) (hg : γ ≤ 0) (v w : V) :
    ENNReal.ofReal (4 * (warm R v * cool R w)) *
      (pairWeight γ (v-w) * ENNReal.ofReal (‖cross v w‖^2)) ≤
    ENNReal.ofReal (4 * fraction R) * ENNReal.ofReal (kernel γ R v w) := by
  have hp := (fraction_bounds hr).1
  have hv := gas_positive (show 0 < R by linarith) v
  have hw := gas_positive (show (0 : ℝ) < 1/2 by norm_num) w
  have hprod : 0 ≤ gas R v * gas (1/2) w := mul_nonneg hv.le hw.le
  have hcoef :
      4 * (warm R v * cool R w) ≤
        4 * fraction R * (gas R v * gas (1/2) w) := by
    unfold warm cool
    calc
      _ = (4 * fraction R * (gas R v * gas (1/2) w)) *
          (1 - fraction R) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (sub_le_self _ hp.le)
  calc
    _ ≤ ENNReal.ofReal (4 * fraction R * (gas R v * gas (1/2) w)) *
          ENNReal.ofReal (weight γ v w) := by
      exact mul_le_mul (ENNReal.ofReal_le_ofReal hcoef)
        (angular_weight hγ hg) (by positivity) (by positivity)
    _ = _ := by
      unfold kernel
      rw [ENNReal.ofReal_mul (show 0 ≤ 4 * fraction R by positivity),
        ENNReal.ofReal_mul hprod, mul_assoc]

open Matrix in
private lemma mixed_angular_swap (γ : ℝ) (v w : V) :
    pairWeight γ (w-v) * ENNReal.ofReal (‖cross w v‖^2) =
      pairWeight γ (v-w) * ENNReal.ofReal (‖cross v w‖^2) := by
  have hcross : ‖cross w v‖^2 = ‖cross v w‖^2 := by
    first
    | have heq : cross w v = -cross v w := by
        unfold cross
        rw [cross_anticomm] <;> rfl
      rw [heq, norm_neg]
    | rw [(Cluster.pair_cross_bounds w v).1,
        (Cluster.pair_cross_bounds v w).1, norm_sub_rev w v]
      ring
  unfold pairWeight
  rw [norm_sub_rev w v, hcross]

theorem mixed_pointwise (hr : 2 ≤ R) (hγ : -3 ≤ γ) (hg : γ ≤ 0) (v w : V) :
    pairWeight γ (v-w) * ENNReal.ofReal
      (‖cross (v-w) (√(sample R w) • slope R v - √(sample R v) • slope R w)‖^2) ≤
    ENNReal.ofReal (4*fraction R) *
       (ENNReal.ofReal (kernel γ R v w) + ENNReal.ofReal (kernel γ R w v)) := by
  obtain ⟨_, hc, hw, _⟩ := sample_bounds hr
  have h₁ : 0 ≤ 4 * (warm R v * cool R w) :=
    mul_nonneg (by norm_num) (mul_nonneg (hw v).le (hc w).le)
  have h₂ : 0 ≤ 4 * (warm R w * cool R v) :=
    mul_nonneg (by norm_num) (mul_nonneg (hw w).le (hc v).le)
  have hforward := mixed_term hr hγ hg v w
  have hbackward := mixed_term hr hγ hg w v
  rw [mixed_angular_swap γ v w] at hbackward
  calc
    _ ≤ pairWeight γ (v-w) * ENNReal.ofReal
          (4 * (warm R v * cool R w + warm R w * cool R v) *
            ‖cross v w‖^2) := by
      exact mul_le_mul_of_nonneg_left
        (ENNReal.ofReal_le_ofReal (local_charge hr v w hc hw))
        (by positivity)
    _ = (ENNReal.ofReal (4 * (warm R v * cool R w)) +
          ENNReal.ofReal (4 * (warm R w * cool R v))) *
          (pairWeight γ (v-w) * ENNReal.ofReal (‖cross v w‖^2)) := by
      rw [mul_add, ENNReal.ofReal_mul (add_nonneg h₁ h₂),
        ENNReal.ofReal_add h₁ h₂, mul_left_comm]
    _ ≤ _ := by
      rw [add_mul, mul_add]
      exact add_le_add hforward hbackward

end Bath

end Landau
