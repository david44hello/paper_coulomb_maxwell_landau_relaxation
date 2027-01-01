-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpCapSmooth
public import Landau.SharpRateContinuous
public import Landau.SharpRelativeContrib
public import Landau.SharpRotation
public import Landau.SharpRowScalar
public import Landau.SharpIntegralSum
public import Landau.SharpScalarNormalized
public import Landau.ClusterCostConvex
public import Landau.ClusterNormalize
public import Landau.ClusterRateToCost
public import Landau.ClusterScaleCost

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

private theorem point_charge (hc : MarkCut 1 ψ) (hn : 100 ≤ Count n) (hg : γ ≤ 0)
    {ε : ℝ} (he : 0 < ε) (x : Gas n) (hx : energy x = 3*Count n) (j : Idx n) :
    softCoeff γ ε 0 j x * ‖rotation (cap ψ n) 0 j x‖^2 ≤
      192 * ((1/16:ℝ)^(γ/2) * (Count n)^(γ/2)) * Count n * ‖x j‖^2 *
        (band (Count n)).indicator (fun _ => (1:ℝ)) (x 0) := by
  obtain ⟨hs,_,_,_,ho,hd⟩ := cut_bounds hc (Count n)
  have hp : 0 ≤ (band (Count n)).indicator (fun _ => (1:ℝ)) (x 0) :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hN : 0 < Count n := by linarith
  by_cases hj : j = 0
  · subst j
    have h0 : cross 0 (0:V) = 0 := by unfold cross; rw [cross_self]; rfl
    simp only [rotation,sub_self,h0,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero]
    positivity
  change _ * ‖rotation (fun y : Gas n => cut ψ (Count n) (‖y 0‖^2)) 0 j x‖^2 ≤ _
  rw [(radial_rotation hs x j hj).1]
  by_cases hb : x 0 ∈ band (Count n)
  · rw [Set.indicator_of_mem hb, mul_one, ← mul_assoc (192 : ℝ)]
    exact rotation_estimate hn hg he hx hb j hj (hd _)
  · rw [(ho _ hb).2,Set.indicator_of_notMem hb]
    simp

theorem charge_bound (hc : MarkCut 1 ψ) (hn : 100 ≤ Count n) (hg : γ ≤ 0) :
    cost γ (rotation (cap ψ n)) ≤ ENNReal.ofReal
      (2 / (Count n * (Count n-1)) *
        (2 * (192 * ((1/16:ℝ)^(γ/2) * (Count n)^(γ/2)) * Count n *
          (3 * Count n) * area n))) := by
  have hu := (cap_smooth hc n).1
  apply cost_from_pairs hg hu
  intro ε he
  let g : Idx n → Idx n → Field n :=
    fun i j x => softCoeff γ ε i j x * ‖rotation (cap ψ n) i j x‖^2
  have hs (i j : Idx n) : (∫ x, g i j x ∂πN n) = ∫ x, g j i x ∂πN n :=
    integral_congr_ae (ae_of_all _ (charge_int hu γ he i j).2)
  have h0 (i : Idx n) : (∫ x, g i i x ∂πN n) = 0 := by
    have hz : cross 0 (0:V) = 0 := by unfold cross; rw [cross_self]; rfl
    simp [g,rotation,hz]
  have hf (i : Idx n) (hi : i ≠ 0) (j : Idx n) (hj : j ≠ 0) :
      (∫ x, g i j x ∂πN n) = 0 := by
    have hz (x : Gas n) : rotation (cap ψ n) i j x = 0 :=
      (radial_rotation (cut_bounds hc _).1 x j hj).2 i hi
    simp [g,hz]
  have hrow := total_row (g := fun i j => ∫ x, g i j x ∂πN n) hs h0 hf
  have hsum := combine_rows (q := g 0) (fun j => (charge_int hu γ he 0 j).1) hn
    (point_charge hc hn hg he)
  have hden : 0 ≤ 2 / (Count n * (Count n-1)) :=
    div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
  apply mul_le_mul_of_nonneg_left _ hden
  exact hrow.trans_le (mul_le_mul_of_nonneg_left hsum (by norm_num))

theorem normalized_cost (hc : MarkCut 1 ψ) (hn : 100 ≤ Count n) (hg : γ ≤ 0)
    (hz : 0 < normMass (cap ψ n)) (ha : area n ≤ 20*exp 20*normMass (cap ψ n)) :
    production γ (mix (scaleRoot (cap ψ n) (normMass (cap ψ n))) (1/2)) ≤
      ENNReal.ofReal (50000 * exp 20 * (1/16:ℝ)^(γ/2) * (Count n)^(γ/2)) := by
  have hu := (cap_smooth hc n).1
  have hp : 0 < (1/2 : ℝ) := by norm_num
  have hm := mix_cost (scaled_root_data hu hz).1 hp (by norm_num) γ
  rw [scale_cost hu hz] at hm
  have hN : 0 < Count n := by linarith
  have hx : 0 ≤ (1/16:ℝ)^(γ/2) * (Count n)^(γ/2) := by positivity
  have hb := ENNReal.ofReal_le_ofReal (row_bound hn hz ha hx le_rfl)
  rw [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_mul (inv_nonneg.mpr hz.le),
    ← mul_assoc (50000 * exp 20)] at hb
  exact hm.trans (le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (charge_bound hc hn hg) bot_le) bot_le) hb)

end Sharp

end Landau
