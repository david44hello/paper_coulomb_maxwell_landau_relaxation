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

theorem moment_split {R M C : ℝ} (hr : 100 ≤ R) (hk : 5 ≤ k)
    (ha : Group R A) (hC : 0 < C) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    (he : p * R^(2*k-2) = 1)
    (hM : M ≤ (1-p) * C + p * ((A.card : ℝ) * (2*R)^(2*k) + Count n * C) / Count n) :
    M ≤ 2*C + 2^(2*k) := by
  have hR : 0 < R := by linarith only [hr]
  have hN : 0 < Count n := by
    unfold Count
    positivity
  have hscale : p * R^(2*k) = R^2 := by
    rw [Real.rpow_sub hR, Real.rpow_two, ← mul_div_assoc] at he
    have hs := (div_eq_iff (pow_ne_zero 2 hR.ne')).mp he
    simpa only [one_mul] using hs
  have hcard : R^2 * (A.card : ℝ) ≤ Count n := by
    linarith only [ha.upper, hN]
  have hbound :
      (2:ℝ)^(2*k) * (R^2 * (A.card : ℝ)) / Count n ≤ 2^(2*k) := by
    apply (div_le_iff₀ hN).2
    exact mul_le_mul_of_nonneg_left hcard (by positivity)
  calc
    M ≤ (1-p) * C + p * ((A.card : ℝ) * (2*R)^(2*k) + Count n * C) / Count n :=
      hM
    _ = C + (2:ℝ)^(2*k) * (R^2 * (A.card : ℝ)) / Count n := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hR.le, ← hscale]
      field_simp
      <;> ring
    _ ≤ 2*C + 2^(2*k) := by
      exact add_le_add (by linarith only [hC]) hbound

end Cluster

end Landau
