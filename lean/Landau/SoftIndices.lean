-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

theorem linear_indices (ha : 0 < α) (ha' : α ≤ 1) (hk : 2 ≤ k) (hl : k ≤ kLinear α) :
    let s := (2-α)/α
    0 < s ∧ 2*k-2 - s*(1-α/2) ≤ k+1 ∧ midPower k α s = ratePower k α := by
  intro s
  have hs : s * α = 2 - α := div_mul_cancel₀ (2 - α) ha.ne'
  have ht : s = 2 / α - 1 := by
    unfold s
    rw [sub_div, div_self ha.ne']
  refine ⟨?_, ?_, ?_⟩
  · exact div_pos (by linarith : 0 < 2 - α) ha
  · unfold kLinear at hl
    linarith only [hl, hs, ht]
  · unfold midPower ratePower
    linarith only [hs]

theorem critical_indices (ha : 0 < α) (ha' : α ≤ 1)
    (hl : kLinear α < k) (hk : k ≤ kStar α) :
    let s := 2*(k-3)/(2-α)
    2 ≤ k ∧ 0 < s ∧ 2*k-2 - s*(1-α/2) ≤ k+1 ∧ 1 ≤ midPower k α s ∧
      midPower k α s ≤ k ∧ k-1 + (k-midPower k α s)*(2-α)/α = 4/α := by
  intro s
  have hd : 0 < 2 - α := by linarith
  have htwo : (2 : ℝ) ≤ 2 / α := by
    apply (le_div_iff₀ ha).2
    linarith
  have hthree : 3 < k := by
    unfold kLinear at hl
    linarith
  have hs : 0 < s :=
    div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hthree)) hd
  have hcancel : s * (2 - α) = 2 * (k - 3) :=
    div_mul_cancel₀ (2 * (k - 3)) hd.ne'
  have hidx : (k - 1) * α + (k - midPower k α s) * (2 - α) = 4 := by
    unfold midPower
    calc
      _ = (k - 1) * α + 2 * (2 - α) - α / 2 * (s * (2 - α)) := by ring
      _ = 4 := by rw [hcancel]; ring
  have hbound : (k - 1) * α ≤ 4 := by
    apply (le_div_iff₀ ha).mp
    unfold kStar at hk
    linarith only [hk]
  refine ⟨?_, hs, ?_, ?_, ?_, ?_⟩
  · linarith only [hthree]
  · linarith only [hcancel]
  · unfold midPower
    linarith only [hthree, mul_pos ha hs]
  · by_contra! h
    have hn : (k - midPower k α s) * (2 - α) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr h) hd
    linarith only [hn, hbound, hidx]
  · apply (eq_div_iff ha.ne').2
    rw [add_mul, div_mul_cancel₀ _ ha.ne']
    exact hidx

end Soft

end Landau
