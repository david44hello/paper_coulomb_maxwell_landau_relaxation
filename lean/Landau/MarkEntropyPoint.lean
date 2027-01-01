-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkCoins
public import Landau.MarkSupport
public import Landau.MarkPos

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma mark_entropy_split (f k : ℝ) :
    k * (f * log f) =
      (f * k) * log (f * k) + (-(k * log k)) * f := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hk : k = 0
  · simp [hk]
  rw [Real.log_mul hf hk]
  ring

private lemma mark_entropy_bound {f k : ℝ} (hf : 0 ≤ f)
    (hk : k ∈ Icc (0 : ℝ) 1) :
    (f * k) * log (f * k) ≤ k * (f * max (log f) 0) := by
  by_cases hf0 : f = 0
  · simp [hf0]
  by_cases hk0 : k = 0
  · simp [hk0]
  have hlog : log (f * k) ≤ max (log f) 0 := by
    rw [Real.log_mul hf0 hk0]
    calc
      log f + log k ≤ log f :=
        add_le_of_nonpos_right (Real.log_nonpos hk.1 hk.2)
      _ ≤ max (log f) 0 := le_max_left _ _
  calc
    (f * k) * log (f * k) ≤ (f * k) * max (log f) 0 :=
      mul_le_mul_of_nonneg_left hlog (mul_nonneg hf hk.1)
    _ = k * (f * max (log f) 0) := by ring

theorem marked_entropy_point {n : ℕ} {L : ℝ} {ψ : ℝ → ℝ} (hc : MarkCut L ψ)
    (x : Gas n) (F : Field n) (hf : 0 ≤ F x)
    (hcoin : (∑ J : Finset (Idx n), -(maskWeight (fun s => ψ s ^ 2) J x *
      log (maskWeight (fun s => ψ s ^ 2) J x))) ≤ markTail L x) :
    F x * log (F x) ≤ (bad n L).indicator (fun y => F y * max (log (F y)) 0) x +
      (∑ J, sector F (fun s => ψ s ^ 2) J x * log (sector F (fun s => ψ s ^ 2) J x)) +
      markTail L x * F x := by
  let p : ℝ → ℝ := fun s => ψ s ^ 2
  let K : Finset (Idx n) → ℝ := fun J => maskWeight p J x
  let B : ℝ := (bad n L).indicator (fun y => F y * max (log (F y)) 0) x
  have hp : ∀ s, p s ∈ Icc (0 : ℝ) 1 := by
    intro s
    obtain ⟨h0, h1⟩ := hc.between s
    change ψ s ^ 2 ∈ Icc (0 : ℝ) 1
    refine ⟨sq_nonneg _, ?_⟩
    rw [sq]
    exact (mul_le_of_le_one_right h0 h1).trans h1
  have hsum : (∑ J, K J) = 1 := (mark_coins p hp x).1
  have hB : 0 ≤ B := by
    by_cases hb : x ∈ bad n L
    · simp only [B, Set.indicator_of_mem hb]
      exact mul_nonneg hf (le_max_right _ _)
    · simp [B, hb]
  have hterm (J : Finset (Idx n)) :
      K J * (F x * log (F x)) ≤
        K J * B + sector F p J x * log (sector F p J x) +
          (-(K J * log (K J))) * F x := by
    have hk : K J ∈ Icc (0 : ℝ) 1 := mark_prob hc x J
    rw [mark_entropy_split]
    refine add_le_add ?_ le_rfl
    by_cases ha : x ∈ admissible J
    · have hs : sector F p J x = F x * K J := by
        simp only [sector, Set.indicator_of_mem ha, K]
      rw [hs]
      exact le_add_of_nonneg_left (mul_nonneg hk.1 hB)
    · have hs : sector F p J x = 0 := by
        simp [sector, ha]
      rw [hs, zero_mul, add_zero]
      by_cases hz : K J = 0
      · simp [hz]
      have hb : x ∈ bad n L := by
        change 3 / 2 * Count n < markTail L x
        change ¬markEnergy J x ≤ 3 / 2 * Count n at ha
        exact lt_of_lt_of_le (lt_of_not_ge ha) (mark_support hc x J hz).2.2
      simp only [B, Set.indicator_of_mem hb]
      exact mark_entropy_bound hf hk
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun J _ => hterm J)
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul] at htotal
  exact htotal.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoin hf))

end Landau
