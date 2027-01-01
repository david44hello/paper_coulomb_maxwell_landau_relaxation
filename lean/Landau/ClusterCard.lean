-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}
open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

private lemma group_card_bounds (hr : 100 ≤ R) (h : Group R A) :
    16 * A.card ≤ n + 2 ∧ 4 + A.card ≤ n ∧
    (A.card : ℝ) * 16 ≤ Count n ∧
    8 * ((A.card : ℝ) * R) ≤ Count n := by
  have hs : R ≤ R ^ 2 := by
    nlinarith [sq_nonneg (R - 1)]
  have h₁ : 16 ≤ 32 * R ^ 2 := by
    linarith only [hr, hs]
  have h₂ : 8 * R ≤ 32 * R ^ 2 := by
    linarith only [hr, hs]
  have hc : 0 ≤ (A.card : ℝ) := by positivity
  have hsmall : (16 : ℝ) * A.card ≤ Count n :=
    (mul_le_mul_of_nonneg_right h₁ hc).trans h.upper
  have ht : 16 * A.card ≤ n + 2 := by
    unfold Count at hsmall
    exact_mod_cast hsmall
  have hN : (16 : ℝ) ≤ Count n := by
    linarith only [hr, hs, h.large]
  have hn : 16 ≤ n + 2 := by
    unfold Count at hN
    exact_mod_cast hN
  refine ⟨ht, by omega, ?_, ?_⟩
  · rw [mul_comm]
    exact hsmall
  · calc
      8 * ((A.card : ℝ) * R) = 8 * R * A.card := by ring
      _ ≤ Count n := (mul_le_mul_of_nonneg_right h₂ hc).trans h.upper

theorem group_frame (hr : 100 ≤ R) (h : Group R A) :
    ∃ m, 4 ≤ m ∧ Nonempty (Frame A m) := by
  obtain ⟨_, hn, _, _⟩ := group_card_bounds hr h
  refine ⟨n - A.card, by omega, make_frame ?_⟩
  omega

theorem group_counts (hr : 100 ≤ R) (h : Group R A) (r : Frame A m) :
    16 * A.card ≤ n+2 ∧ A.card * (16:ℝ) ≤ Count n ∧ Count n ≤ 2 * Count m ∧
    4 ≤ m ∧ (A.card : ℝ) * R ≤ Count m / 4 := by
  obtain ⟨ht, hn, hsmall, hR⟩ := group_card_bounds hr h
  have hsize := r.size
  have hcount := r.count
  have hc : 0 ≤ (A.card : ℝ) := by positivity
  have hm : Count n ≤ 2 * Count m := by
    linarith only [hcount, hsmall, hc]
  refine ⟨ht, hsmall, hm, by omega, ?_⟩
  linarith only [hR, hm]

end Cluster

end Landau
