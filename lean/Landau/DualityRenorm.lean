-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.DualityDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Duality

variable {f a b : V → ℝ} {K L ε r : ℝ} {μ ν : Measure V}

theorem normalize_test [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hk : 0 < K) (hb : Below K a) (hl : 0 < L) (ha : Lip L a)
    (hr : r < value μ ν a) :
    ∃ (b : V → ℝ) (D : ℝ), 0 < D ∧ Below D b ∧ Lip D b ∧
      (∫ v, exp (b v) ∂ν) ≤ 1 ∧ r < ∫ v, b v ∂μ := by
  have hLip : LipschitzWith (Real.toNNReal L) a := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro u v
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hl.le]
    exact ha u v
  have hi : Integrable a μ := by
    refine (integrable_const (μ := μ) K).mono'
      hLip.continuous.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hb x
  let m : ℝ := ∫ v, exp (a v) ∂ν
  let c : ℝ := 1 - m
  have hm : m ≤ exp (m - 1) := by
    simpa only [sub_add_cancel] using Real.add_one_le_exp (m - 1)
  have hcm : exp c * m ≤ 1 := by
    calc
      exp c * m ≤ exp c * exp (m - 1) :=
        mul_le_mul_of_nonneg_left hm (Real.exp_pos c).le
      _ = 1 := by
        rw [← Real.exp_add, show c + (m - 1) = 0 by
          dsimp only [c]
          ring, Real.exp_zero]
  refine ⟨fun v => a v + c, K + L + |c|, by positivity, ?_, ?_, ?_, ?_⟩
  · intro x
    calc
      |a x + c| ≤ |a x| + |c| := abs_add_le _ _
      _ ≤ K + L + |c| := by linarith [hb x]
  · intro u v
    change |a u + c - (a v + c)| ≤ (K + L + |c|) * ‖u - v‖
    rw [show a u + c - (a v + c) = a u - a v by ring]
    exact (ha u v).trans
      (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg c]) (norm_nonneg _))
  · change (∫ v, exp (a v + c) ∂ν) ≤ 1
    simp only [Real.exp_add, integral_mul_const]
    change m * exp c ≤ 1
    rw [mul_comm]
    exact hcm
  · change r < ∫ v, a v + c ∂μ
    have hc : (∫ _ : V, c ∂μ) = c := by simp
    rw [integral_add hi (integrable_const c), hc]
    change r < (∫ x, a x ∂μ) - m + 1 at hr
    dsimp only [c]
    linarith

end Duality

end Landau
