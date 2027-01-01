-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Regularization

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

def exponentialPower (γ : ℝ) (v : V) := ‖v‖ ^ (2+γ) * exp (aStar*‖v‖^2)

def hot (γ : ℝ) (v : V) :=
  if 1 / (2*aStar) ≤ ‖v‖^2 then exponentialPower γ v else 0

theorem ep_pos (γ : ℝ) (v : V) : 0 ≤ exponentialPower γ v := by
  unfold exponentialPower
  positivity

theorem hot_pos (γ : ℝ) (v : V) : 0 ≤ hot γ v := by
  unfold hot
  split
  · exact ep_pos _ _
  · exact le_rfl

theorem split_ep {γ : ℝ} (hγ : -2 ≤ γ) (hg : γ ≤ 0) (v : V) :
    exponentialPower γ v ≤ hot γ v + 2000 := by
  unfold hot
  split
  · linarith
  rename_i hv
  have hv' : ‖v‖ ^ 2 < 1000 := by norm_num [aStar] at hv; exact hv
  have h1 : ‖v‖ ^ (2 + γ) ≤ 1000 := by
    rcases le_total ‖v‖ 1 with h | h
    · exact (Real.rpow_le_one (norm_nonneg _) h (by linarith)).trans (by norm_num)
    · calc
        _ ≤ ‖v‖ ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
        _ ≤ _ := by rw [Real.rpow_two]; exact hv'.le
  have h2 : exp (aStar*‖v‖^2) ≤ 2 := by
    calc
      _ ≤ exp (1/2) := Real.exp_le_exp.mpr (by unfold aStar; linarith)
      _ ≤ _ := (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
        (by norm_num)
  unfold exponentialPower
  exact (mul_le_mul h1 h2 (exp_pos _).le (by norm_num)).trans (by norm_num)

theorem q_symm (γ ε : ℝ) (φ : ℝ → ℝ) (v w : V) :
    pairQ γ ε φ v w = pairQ γ ε φ w v := by
  have hcross : cross v w = -cross w v := by
    ext j
    simp only [cross, ← cross_anticomm w.ofLp v.ofLp]
    rfl
  unfold pairQ
  rw [norm_sub_rev v w, hcross, norm_neg]
  ring

def pairEnvelope (γ : ℝ) (v w : V) :=
  32*aStar^2*(exponentialPower γ v * ‖w‖^2 + exponentialPower γ w * ‖v‖^2) -
    aStar/5 * (hot γ v * (1-‖w‖^2/12) + hot γ w * (1-‖v‖^2/12))

theorem pair_envelope {γ ε : ℝ} {v w : V} (hv : ‖w‖ ≤ ‖v‖)
    (high : 1000 ≤ ‖v‖^2 → ‖w‖^2 ≤ 12 →
      pairQ γ ε (fun s => exp (aStar*s)) v w ≤ -(aStar/5) * exponentialPower γ v)
    (rest : pairQ γ ε (fun s => exp (aStar*s)) v w ≤
      32*aStar^2 * exponentialPower γ v * ‖w‖^2) :
    pairQ γ ε (fun s => exp (aStar*s)) v w ≤ pairEnvelope γ v w := by
  have h1 := ep_pos γ v
  have h2 := ep_pos γ w
  have ha : 0 < aStar := by norm_num [aStar]
  have hv2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have hcoef : 1 / (2*aStar) = 1000 := by norm_num [aStar]
  unfold pairEnvelope
  have hl : 0 ≤ 32*aStar^2 * (exponentialPower γ w * ‖v‖^2) := by positivity
  by_cases hh : 1000 ≤ ‖v‖^2
  · by_cases hc : ‖w‖^2 ≤ 12
    · have hhot : hot γ v = exponentialPower γ v := by simp [hot,hcoef,hh]
      have hcold : hot γ w = 0 := by simp [hot,hcoef,show ¬(1000:ℝ) ≤ ‖w‖^2 by linarith]
      rw [hhot,hcold]
      have hp : 0 ≤ 32*aStar^2*(exponentialPower γ v * ‖w‖^2 +
          exponentialPower γ w * ‖v‖^2) := by positivity
      linarith only [hp,high hh hc,
        show 0 ≤ aStar * exponentialPower γ v * ‖w‖^2 by positivity]
    · have hb : hot γ v * (1-‖w‖^2/12) + hot γ w * (1-‖v‖^2/12) ≤ 0 :=
        add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hot_pos _ _) (by linarith))
          (mul_nonpos_of_nonneg_of_nonpos (hot_pos _ _) (by linarith))
      linarith only [rest,hl,mul_nonpos_of_nonneg_of_nonpos ha.le hb]
  · have hw : ¬(1000:ℝ) ≤ ‖w‖^2 := by linarith
    simp only [hot,hcoef,ite_eq_right hh,ite_eq_right hw,zero_mul,add_zero,mul_zero,sub_zero]
    linarith only [rest,hl]

end Landau
