-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut
public import Landau.PowPair

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

private lemma separated_factor {t X a : ℝ} (ht : 0 < t) (hX : 0 < X)
    (ha : 0 ≤ a) (h : X ≤ 16 * t) :
    t ^ (-a) ≤ (16 : ℝ) ^ a * X ^ (-a) := by
  have hb := Real.rpow_le_rpow hX.le h ha
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) ht.le] at hb
  rw [Real.rpow_neg ht.le, Real.rpow_neg hX.le, ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos hX a), mul_comm, ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos ht a)]
  exact hb

private lemma separated_scale (α ε : ℝ) (φ : ℝ → ℝ) (v w : V)
    (ht : 0 < ‖v-w‖^2 + ε) :
    pairQ (-2-α) ε φ v w =
      (‖v-w‖^2 + ε)^(-(α/4)) * (‖v-w‖^2 + ε)^(-(α/4)) *
        pairQ (-2) ε φ v w := by
  unfold pairQ
  rw [show (-2-α)/2 = (-(α/4) + -(α/4)) + (-2 : ℝ)/2 by ring,
    Real.rpow_add ht, Real.rpow_add ht]
  ac_rfl

theorem separated_upper (ha : 0 < α) (ha' : α ≤ 1) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ, testPower k φ → ∀ ε : ℝ, 0 < ε →
    ∀ v w : V, ‖w‖ ≤ ‖v‖ → separatedQ (-2-α) ε φ v w ≤
      C * weight v ^ (ratePower k α/2) * weight w ^ (ratePower k α/2) := by
  obtain ⟨B, hB, hpair⟩ :=
    power_pair_upper (k := k) (γ := -2) (by linarith) (by norm_num) (by norm_num)
  let a : ℝ := α / 4
  let p : ℝ := (k + (-2 : ℝ)/2)/2
  have ha0 : 0 ≤ a := by
    unfold a
    positivity
  have hp : -a + p = ratePower k α / 2 := by
    unfold a p ratePower
    ring
  refine ⟨B * (16 : ℝ)^a * (16 : ℝ)^a, by positivity, ?_⟩
  intro φ hφ ε he v w hvw
  have hv : 0 < weight v := by
    unfold weight
    positivity
  have hw : 0 < weight w := by
    unfold weight
    positivity
  by_cases h : ‖v-w‖^2 < size v w / 16
  · rw [separatedQ, if_pos h]
    positivity
  rw [separatedQ, if_neg h]
  let t : ℝ := ‖v-w‖^2 + ε
  have ht : 0 < t := by
    unfold t
    positivity
  have hs : weight v + weight w ≤ 16 * t := by
    have h' := le_of_not_gt h
    unfold size at h'
    unfold t
    linarith
  have htv : t ^ (-a) ≤ (16 : ℝ)^a * weight v ^ (-a) :=
    separated_factor ht hv ha0 (by linarith only [hs, hw])
  have htw : t ^ (-a) ≤ (16 : ℝ)^a * weight w ^ (-a) :=
    separated_factor ht hw ha0 (by linarith only [hs, hv])
  have hbase : pairQ (-2) ε φ v w ≤ B * weight v ^ p * weight w ^ p :=
    hpair φ 1 (by norm_num) le_rfl hφ.2.1 ε he v w hvw
  calc
    pairQ (-2-α) ε φ v w =
        t ^ (-a) * t ^ (-a) * pairQ (-2) ε φ v w :=
      separated_scale α ε φ v w ht
    _ ≤ t ^ (-a) * t ^ (-a) * (B * weight v ^ p * weight w ^ p) :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    _ ≤ ((16 : ℝ)^a * weight v ^ (-a)) *
        ((16 : ℝ)^a * weight w ^ (-a)) *
        (B * weight v ^ p * weight w ^ p) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul htv htw (by positivity) (by positivity)
    _ = B * (16 : ℝ)^a * (16 : ℝ)^a *
        (weight v ^ (-a) * weight v ^ p) *
        (weight w ^ (-a) * weight w ^ p) := by
      ac_rfl
    _ = B * (16 : ℝ)^a * (16 : ℝ)^a *
        weight v ^ (ratePower k α/2) * weight w ^ (ratePower k α/2) := by
      rw [← Real.rpow_add hv, ← Real.rpow_add hw, hp]

end Soft

end Landau
