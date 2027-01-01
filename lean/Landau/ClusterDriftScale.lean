-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

private lemma drift_card_bound {R M N : ℝ} (hr : 0 < R) (hn : 2 ≤ N)
    (hl : N ≤ 64 * R^2 * M) :
    R^(-4 : ℝ) * (N * (N - 1)) ≤ 4096 * M^2 := by
  have hN : 0 < N := by linarith
  have hfour : R^(4 : ℝ) = R^(4 : ℕ) := by
    simpa using Real.rpow_natCast R 4
  rw [Real.rpow_neg hr.le, hfour, inv_mul_eq_div]
  apply (div_le_iff₀ (by positivity : 0 < R^(4 : ℕ))).2
  calc
    N * (N - 1) ≤ N * N :=
      mul_le_mul_of_nonneg_left (by linarith) hN.le
    _ ≤ (64 * R^2 * M) * (64 * R^2 * M) :=
      mul_self_le_mul_self hN.le hl
    _ = 4096 * M^2 * R^4 := by ring

private lemma drift_algebra {M N c C T X Y P W : ℝ}
    (hc : 0 < c) (hC : 0 < C) (ht : 0 ≤ T)
    (hn : 2 ≤ N) (hm : M ≤ N)
    (hcard : W * (N * (N - 1)) ≤ 4096 * M^2)
    (hcancel : X * Y = 1) (hscale : W * T = P)
    (habs : 2 * C ≤ c / 32768 * P) :
    c / 32768 * P ≤
      X * (M^2 / 2 * (c * Y * T) - 2 * M * N * (C * Y)) /
        (2 * N * (N - 1)) := by
  have hN : 0 < N := by linarith
  have hN' : 0 < N - 1 := by linarith
  have hden : 0 < 2 * N * (N - 1) := by positivity
  apply (le_div_iff₀ hden).2
  calc
    c / 32768 * P * (2 * N * (N - 1)) ≤
        (c / 16384 * P - 2 * C) * (2 * N * (N - 1)) := by
      apply mul_le_mul_of_nonneg_right _ hden.le
      linarith only [habs]
    _ = c * T / 8192 * (W * (N * (N - 1))) -
        2 * (N - 1) * (2 * N * C) := by
      rw [← hscale]
      ring
    _ ≤ c * T / 8192 * (4096 * M^2) - M * (2 * N * C) := by
      apply sub_le_sub
      · exact mul_le_mul_of_nonneg_left hcard (by positivity)
      · exact mul_le_mul_of_nonneg_right (by linarith only [hm, hn])
          (by positivity)
    _ = (X * Y) * (M^2 / 2 * (c * T) - 2 * M * N * C) := by
      rw [hcancel]
      ring
    _ = X * (M^2 / 2 * (c * Y * T) - 2 * M * N * (C * Y)) := by
      ring

theorem drift_blowup (ha : 0 < α) (ha' : α ≤ 1) (hk : kStar α < k)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ R : ℝ in atTop, ∀ n, ∀ A : Finset (Idx n), Group R A →
    d * R^(2*α*(k-kStar α)/(2+α)) ≤
      admixture k R * ((A.card : ℝ)^2/2 * (c * R^(2*k-2) * (thickness α k R)^(-α)) -
        2*A.card*Count n * (C * R^(2*k-2))) / (2 * Count n * (Count n-1)) := by
  have hd : 0 < c / 32768 := by positivity
  refine ⟨c / 32768, hd, ?_⟩
  have hlim := (pancake_scaling (R := 1) ha ha' hk zero_lt_one).2.2.2
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hlim.eventually (eventually_ge_atTop (2 * C / (c / 32768)))] with R hr hbig
  have habs : 2 * C ≤ c / 32768 * R^(2*α*(k-kStar α)/(2+α)) := by
    rw [mul_comm (c / 32768)]
    exact (div_le_iff₀ hd).mp hbig
  obtain ⟨hcancel, hscale, _⟩ := pancake_scaling ha ha' hk hr
  have ht : 0 ≤ (thickness α k R)^(-α) := by
    unfold thickness
    exact Real.rpow_nonneg (Real.rpow_nonneg hr.le _) _
  intro n A hA
  have hm : (A.card : ℝ) ≤ Count n := by
    have hnat : A.card ≤ n + 2 := by
      simpa only [Idx, Fintype.card_fin] using Finset.card_le_univ A
    unfold Count
    exact_mod_cast hnat
  have hpair : (2 : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast hA.pair
  have hn : 2 ≤ Count n := hpair.trans hm
  have hcard := drift_card_bound hr hn hA.lower
  exact drift_algebra hc hC ht hn hm hcard hcancel hscale habs

end Cluster

end Landau
