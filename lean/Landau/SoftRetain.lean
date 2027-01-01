-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut
public import Landau.PovznerTotal

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

private lemma retain_half {q A c t : ℝ} (h : q ≤ A - c * t) :
    q + c / 2 * t ≤ A - c / 2 * t := by
  calc
    q + c / 2 * t ≤ (A - c * t) + c / 2 * t := add_le_add h le_rfl
    _ = A - c / 2 * t := by ring

private lemma retain_pair_sum (Q : Idx n → Idx n → ℝ)
    (B D : Idx n → ℝ) (a : ℝ) :
    (∑ i, ∑ j, (Q i j + a * (B i * D j + B j * D i))) =
      (∑ i, ∑ j, Q i j) + a * (2 * (∑ i, B i) * (∑ j, D j)) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private lemma retain_normalize {N c M q K : ℝ}
    (hN : 1 < N) (hc : 0 < c) (hM : 0 ≤ M)
    (h : (q + c / 2 * (2 * M * (3 * N / 4))) / (2 * N * (N - 1)) ≤ K) :
    q / (2 * N * (N - 1)) ≤ K - c / 4 * (M / N) := by
  have hN0 : 0 < N := by linarith
  have hNm : 0 < N - 1 := sub_pos.mpr hN
  have hd : 0 < 2 * N * (N - 1) := by positivity
  rw [le_sub_iff_add_le]
  refine le_trans ?_ h
  rw [add_div]
  refine add_le_add le_rfl ?_
  apply (le_div_iff₀ hd).mpr
  calc
    c / 4 * (M / N) * (2 * N * (N - 1)) =
        c * ((M / N) * N) * ((N - 1) / 2) := by ring
    _ = c * M * ((N - 1) / 2) := by rw [div_mul_cancel₀ _ hN0.ne']
    _ ≤ c * M * (3 * N / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc.le hM)
    _ = c / 2 * (2 * M * (3 * N / 4)) := by ring

theorem retain_negative {s c C : ℝ} (hs : 0 < s) (hc : 0 < c) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n → ∀ (x : Gas n), x ∈ shell n →
    ∀ Q : V → V → ℝ, (∀ i j, Q (x i) (x j) ≤
      C * weight (x i) ^ (s/2) * weight (x j) ^ (s/2) -
      c * (weight (x i)^s * (1-‖x j‖^2/12) + weight (x j)^s * (1-‖x i‖^2/12))) →
    totalQ Q x ≤ K - c/4 * levelMoment s x := by
  obtain ⟨K, hK, hbound⟩ := summed_drift hs (half_pos hc) hC
  refine ⟨K, hK, ?_⟩
  intro n hn x hx Q hQ
  let Y : Idx n → ℝ := fun i => ‖x i‖ ^ 2
  let B : Idx n → ℝ := fun i => weight (x i) ^ s
  let D : Idx n → ℝ := fun i => 1 - Y i / 12
  let R : Idx n → Idx n → ℝ := fun i j =>
    Q (x i) (x j) + c / 2 * (B i * D j + B j * D i)
  have hY : ∀ i, 0 ≤ Y i := fun i => sq_nonneg _
  have hsum : (∑ i, Y i) = 3 * Count n := hx.1
  have hR := hbound n hn Y R hY hsum (fun i j => retain_half (hQ i j))
  have hones : (∑ _i : Idx n, (1 : ℝ)) = Count n := by
    simp [Idx, Count]
  have hD : (∑ j, D j) = 3 * Count n / 4 := by
    change (∑ j, (1 - Y j / 12)) = 3 * Count n / 4
    rw [Finset.sum_sub_distrib, hones, ← Finset.sum_div, hsum]
    ring
  have hpairs : (∑ i, ∑ j, R i j) =
      (∑ i, ∑ j, Q (x i) (x j)) +
        c / 2 * (2 * (∑ i, B i) * (∑ j, D j)) :=
    retain_pair_sum (fun i j => Q (x i) (x j)) B D (c / 2)
  rw [hpairs, hD] at hR
  have hM : 0 ≤ ∑ i, B i := by
    apply Finset.sum_nonneg
    intro i _
    exact Real.rpow_nonneg (add_nonneg zero_le_one (sq_nonneg _)) _
  have hN : 1 < Count n := by
    unfold Count
    exact_mod_cast (show 1 < n + 2 by omega)
  exact retain_normalize hN hc hM hR

end Soft

end Landau
