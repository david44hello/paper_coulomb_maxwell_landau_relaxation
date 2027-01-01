-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Regularization

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma gaussian_symm_sum {n : ℕ} (f g : Idx n → ℝ) :
    (∑ i, ∑ j, (f i * g j + f j * g i)) =
      (∑ i, f i) * (∑ j, g j) + (∑ i, f i) * (∑ j, g j) := by
  have hswap : (∑ i, ∑ j, f j * g i) = ∑ i, ∑ j, f i * g j := by
    rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib]
  rw [hswap]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

private lemma gaussian_average_bound {N e s q : ℝ}
    (hN : 4 ≤ N) (hs : 0 ≤ s) (he : e ≤ s + N * 2000)
    (hq : q ≤ 32 * aStar ^ 2 * (e * (3 * N) + e * (3 * N)) -
      aStar / 5 * (s * (3 * N / 4) + s * (3 * N / 4))) :
    q / (2 * N * (N - 1)) ≤ 1 - aStar / (10 * N) * s := by
  have hNp : 0 < N := by linarith
  have hNm : 0 < N - 1 := by linarith
  have hden : 0 < 2 * N * (N - 1) := by positivity
  have hcancel :
      aStar / (10 * N) * s * (2 * N * (N - 1)) =
        aStar / 5 * s * (N - 1) := by
    field_simp <;> ring
  apply (div_le_iff₀ hden).2
  rw [sub_mul, one_mul, hcancel]
  have heN := mul_le_mul_of_nonneg_right he hNp.le
  have hsN := mul_nonneg hs hNp.le
  have hNN := mul_nonneg (sub_nonneg.mpr hN) hNp.le
  unfold aStar at hq ⊢
  nlinarith only [hq, heN, hsN, hNN, hs, hNp]

theorem gaussian_average {n : ℕ} (hn : 2 ≤ n)
    (E H Y : Idx n → ℝ) (Q : Idx n → Idx n → ℝ)
    (hQ : ∀ i j, Q i j ≤ 32*aStar^2*(E i * Y j + E j * Y i) -
      aStar/5 * (H i * (1-Y j/12) + H j * (1-Y i/12)))
    (hY : ∑ i, Y i = 3 * Count n)
    (hH : ∀ i, 0 ≤ H i) (hE : ∀ i, E i ≤ H i + 2000) :
    (∑ i, ∑ j, Q i j) / (2 * Count n * (Count n - 1)) ≤
      1 - aStar / (10*Count n) * ∑ i, H i := by
  have hN : (4 : ℝ) ≤ Count n := by
    unfold Count
    exact_mod_cast (show 4 ≤ n + 2 by omega)
  have hconst (c : ℝ) : (∑ _i : Idx n, c) = Count n * c := by
    simp [Finset.sum_const, nsmul_eq_mul, Idx, Count]
  have hZ : (∑ j, (1 - Y j / 12)) = 3 * Count n / 4 := by
    simp only [div_eq_mul_inv, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hconst, hY]
    ring
  have hHs : 0 ≤ ∑ i, H i :=
    Finset.sum_nonneg fun i _ => hH i
  have hEs : (∑ i, E i) ≤ (∑ i, H i) + Count n * 2000 := by
    calc
      _ ≤ ∑ i, (H i + 2000) :=
        Finset.sum_le_sum fun i _ => hE i
      _ = _ := by rw [Finset.sum_add_distrib, hconst]
  refine gaussian_average_bound hN hHs hEs ?_
  calc
    _ ≤ ∑ i, ∑ j, (32 * aStar ^ 2 * (E i * Y j + E j * Y i) -
        aStar / 5 * (H i * (1 - Y j / 12) + H j * (1 - Y i / 12))) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hQ i j
    _ = _ := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [gaussian_symm_sum E Y, gaussian_symm_sum H (fun j => 1 - Y j / 12),
        hY, hZ]

end Landau
