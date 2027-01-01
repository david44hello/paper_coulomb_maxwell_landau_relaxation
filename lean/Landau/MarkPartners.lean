-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkSmooth

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma choose_six_product (m : ℕ) :
    (m + 6).choose 6 * 720 =
      (m + 6) * (m + 5) * (m + 4) * (m + 3) * (m + 2) * (m + 1) := by
  have hc : (m + 6).choose 6 * Nat.factorial 6 *
      Nat.factorial (m + 6 - 6) = Nat.factorial (m + 6) := by
    apply Nat.choose_mul_factorial_mul_factorial
    omega
  rw [Nat.add_sub_cancel, show Nat.factorial 6 = 720 by decide] at hc
  apply mul_right_cancel₀ (Nat.factorial_pos m).ne'
  rw [hc]
  simp only [mul_assoc] <;> rfl

private lemma choose_six_lower (m : ℕ) :
    (m + 1) ^ 6 ≤ (m + 6).choose 6 * 720 := by
  rw [choose_six_product]
  rw [show (m + 1) ^ 6 =
      (m + 1) * (m + 1) * (m + 1) * (m + 1) * (m + 1) * (m + 1) by ring]
  gcongr <;> omega

theorem many_partners {n : ℕ} (hn : 10 ≤ n) {L : ℝ} (hl : 48 ≤ L)
    (x : Gas n) (hx : x ∈ shell n) :
    Count n ^ 6 ≤ 3000000 * (((Finset.univ.filter (fun i => ‖x i‖^2 ≤ L/4)).powersetCard 6).card : ℝ) := by
  let S := Finset.univ.filter (fun i => ‖x i‖^2 ≤ L/4)
  have hs : 3 * Count n / 4 ≤ (S.card : ℝ) :=
    very_slow_count x hx hl
  have hN : (12 : ℝ) ≤ Count n := by
    unfold Count
    exact_mod_cast (show 12 ≤ n + 2 by omega)
  have h6R : (6 : ℝ) ≤ (S.card : ℝ) := by
    linarith
  have h6 : 6 ≤ S.card := by
    exact_mod_cast h6R
  let m := S.card - 6
  have hm : S.card = m + 6 := (Nat.sub_add_cancel h6).symm
  have hcast : ((m + 6 : ℕ) : ℝ) = (m : ℝ) + 6 := by
    norm_num
  rw [hm, hcast] at hs
  have hb : Count n ≤ 4 * ((m : ℝ) + 1) := by
    linarith only [hs, hN]
  have hp : ((m : ℝ) + 1) ^ 6 ≤ ((m + 6).choose 6 : ℝ) * 720 := by
    exact_mod_cast choose_six_lower m
  change Count n ^ 6 ≤ 3000000 * ((S.powersetCard 6).card : ℝ)
  rw [Finset.card_powersetCard, hm]
  calc
    Count n ^ 6 ≤ (4 * ((m : ℝ) + 1)) ^ 6 :=
      pow_le_pow_left₀ (by linarith) hb 6
    _ = (4 : ℝ) ^ 6 * ((m : ℝ) + 1) ^ 6 := mul_pow _ _ _
    _ ≤ (4 : ℝ) ^ 6 * (((m + 6).choose 6 : ℝ) * 720) :=
      mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = 2949120 * ((m + 6).choose 6 : ℝ) := by ring
    _ ≤ 3000000 * ((m + 6).choose 6 : ℝ) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end Landau
