-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterPair
public import Landau.ClusterGoodScalar
public import Landau.ClusterSeparation
public import Landau.ClusterCross

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

theorem positive_change (hk : 5 ≤ k) :
    ∃ K : ℝ, 128 ≤ K ∧ ∀ α : ℝ, 0 < α → α ≤ 1 → ∀ R δ a, Regime R δ a →
    ∀ ε : ℝ, 0 < ε → ε ≤ (a*δ)^2 →
    ∀ v ∈ slab R δ a, ∀ w ∈ slab R δ a, K*a*δ ≤ ‖v-w‖ →
      lower k/136 * R^(2*k-2) * δ^(-α) ≤ changeQ α ε k v w := by
  obtain ⟨hl,hu⟩ := positive_constants hk
  obtain ⟨K,hK,hbound⟩ := far_penalty hl hu
  refine ⟨K,hK,?_⟩
  intro α ha ha' R δ a h ε he he' v hv w hw hfar
  obtain ⟨hR,ha0,_,_⟩ := h.bounds
  have hd := h.thin
  obtain ⟨hr,hdiff⟩ := slab_pair h hv hw
  have hcross := slab_cross_lower h (slab_size h hv).1 hr hdiff hK hfar (pair_cross_bounds v w).1
  have hb := hbound R ‖v-w‖ a δ hR ha0 hd hfar
  have hg := mul_le_mul (local_gain (w := w) hk h hv) hcross (by positivity) (by
    exact (mul_pos hl (Real.rpow_pos_of_pos hR _)).le.trans (local_gain (w := w) hk h hv))
  have hpen := local_penalty hk h.large v w (slab_size h hv).2 (slab_size h hw).2
  have hs : (‖v‖^2 - ‖w‖^2)^2 ≤ (16*R*a*δ)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have hneg := hpen.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  let φ := fun s : ℝ => s^k
  have hval : lower k * R^(2*k-4) * (R^2*‖v-w‖^2 / 16) ≤
      (deriv (deriv φ) (‖v‖^2) + deriv (deriv φ) (‖w‖^2)) * ‖cross v w‖^2 -
      (deriv φ (‖v‖^2) - deriv φ (‖w‖^2)) * (‖v‖^2-‖w‖^2) := by
    unfold φ
    linarith only [hg,hneg,mul_le_mul_of_nonneg_left hb (Real.rpow_pos_of_pos hR (2*k-4)).le]
  have hsmall : ε ≤ ‖v-w‖^2 := by
    refine he'.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
    exact le_trans (by nlinarith [show 0 < a*δ by positivity] : a*δ ≤ K*a*δ) hfar
  have hε : ε ≤ δ^2 := he'.trans
    (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hd.le (by linarith [h.aspect])) 2)
  have hs' := singular_lower ha ha' hd he hε hr
  have hpos : 0 < ‖v-w‖^2 + ε := by positivity
  have hsing : 0 < singular α ε v w := by unfold singular; positivity
  rw [changeQ,pairQ,singular_factor α he,← mul_div_assoc]
  conv_rhs => rw [div_mul_eq_mul_div]
  rw [le_div_iff₀ hpos,
    ← power_scale hR k]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hval (by positivity : 0 ≤ 4 * singular α ε v w))
  have ha1 := mul_le_mul_of_nonneg_left hsmall
    (by positivity : 0 ≤ lower k * R^(2*k-4) * R^2 * δ^(-α))
  have ha2 := mul_le_mul_of_nonneg_left hs'
    (by positivity : 0 ≤ lower k * R^(2*k-4) * R^2 * ‖v-w‖^2)
  linarith only [ha1,ha2]

end Cluster

end Landau
