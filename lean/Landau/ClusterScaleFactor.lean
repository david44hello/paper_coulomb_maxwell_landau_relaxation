-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterCrossScale

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

private lemma angular_size_bound {N b R p U W C Z : ℝ}
    (hN : 2 ≤ N) (hb : 0 ≤ b) (hu : 32 * R^2 * b ≤ N)
    (hU : p * U ≤ R^4) (hW : p * W ≤ R^2)
    (hc : 0 < C) (hZ : 0 < Z) :
    p * (Z⁻¹ * (2 / (N * (N - 1)) *
      (b^2 * (C * Z * U) + 2 * b * N * (C * Z * W)))) ≤ C := by
  have hNp : 0 < N := by linarith only [hN]
  have hNm : 0 < N - 1 := by linarith only [hN]
  have hD : 0 < N * (N - 1) := mul_pos hNp hNm
  have h1 := mul_le_mul_of_nonneg_left hU (sq_nonneg b)
  have h2 := mul_le_mul_of_nonneg_left hW
    (show 0 ≤ 2 * b * N by positivity)
  have hsq := mul_le_mul hu hu (by positivity) hNp.le
  have hcross := mul_le_mul_of_nonneg_right hu hNp.le
  have hhalf := mul_le_mul_of_nonneg_left hN hNp.le
  have hbound :
      2 * (b^2 * (p * U) + 2 * b * N * (p * W)) ≤ N * (N - 1) := by
    ring_nf at h1 h2 hsq hcross hhalf ⊢
    linarith only [h1, h2, hsq, hcross, hhalf, sq_nonneg N]
  calc
    _ = C * ((2 * (b^2 * (p * U) + 2 * b * N * (p * W))) /
        (N * (N - 1))) := by
      field_simp [hZ.ne', hNp.ne', hNm.ne'] <;> ring
    _ ≤ C * 1 := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      apply (div_le_iff₀ hD).2
      rw [one_mul]
      exact hbound
    _ = C := mul_one C

theorem angular_size_control (ha : 0 < α) (ha' : α ≤ 1) (hk : kStar α < k)
    (hr : 100 ≤ R) {C : ℝ} (hc : 0 < C) (hA : Group R A) (hZ : 0 < Z) :
    admixture k R * (Z⁻¹ * (2 / (Count n * (Count n-1)) *
      ((A.card:ℝ)^2 * (C*Z*((thickness α k R)^(-α) / (thickness α k R)^2)) +
        2*A.card*Count n*(C*Z*((thickness α k R)^2)⁻¹)))) ≤ C := by
  obtain ⟨hU, hW⟩ := thickness_cost ha ha' hk hr
  have hN : (2 : ℝ) ≤ Count n := by
    unfold Count
    exact_mod_cast (show 2 ≤ n + 2 by omega)
  exact angular_size_bound hN (by positivity) hA.upper hU hW hc hZ

end Cluster

end Landau
