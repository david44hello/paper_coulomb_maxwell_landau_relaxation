-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterGeometry
public import Landau.ClusterPowerDiff
public import Landau.ClusterComparePower
public import Landau.ClusterRateScale

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

def upper (k : ℝ) := k*(k-1)*4^(k-2)
def lower (k : ℝ) := k*(k-1)*(1/4:ℝ)^(k-2)

theorem positive_constants (hk : 5 ≤ k) : 0 < lower k ∧ 0 < upper k := by
  have h1 : 0 < k-1 := by linarith
  have h2 : 0 < k := by linarith
  unfold upper lower
  constructor <;> positivity

theorem power_scale (hr : 0 < R) (k : ℝ) :
    R^(2*k-4) * R^2 = R^(2*k-2) := by
  rw [← Real.rpow_two,← Real.rpow_add hr]
  congr 1
  ring

theorem local_penalty (hk : 5 ≤ k) (hr : 100 ≤ R) (v w : V)
    (hv : ‖v‖ ≤ 2*R) (hw : ‖w‖ ≤ 2*R) :
    (deriv (fun t : ℝ => t^k) (‖v‖^2) - deriv (fun t : ℝ => t^k) (‖w‖^2)) *
      (‖v‖^2-‖w‖^2) ≤ upper k * R^(2*k-4) * (‖v‖^2-‖w‖^2)^2 := by
  have hR : 0 < R := by linarith
  have h := power_lip hk (sq_nonneg ‖v‖) (sq_nonneg ‖w‖)
    (pow_le_pow_left₀ (norm_nonneg _) hv 2)
    (pow_le_pow_left₀ (norm_nonneg _) hw 2)
  have heq : ((2*R)^2)^(k-2) = 4^(k-2) * R^(2*k-4) := by
    rw [mul_pow,show (2:ℝ)^2 = 4 by norm_num,Real.mul_rpow (by norm_num) (sq_nonneg _),
      ← Real.rpow_two R,← Real.rpow_mul hR.le]
    ring_nf
  rw [heq] at h
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans_eq ?_
  rw [mul_assoc,← pow_two,sq_abs]
  unfold upper
  ring

theorem local_gain (hk : 5 ≤ k) (h : Regime R δ a) {v w : V} (hv : v ∈ slab R δ a) :
    lower k * R^(2*k-4) ≤
      deriv (deriv (fun t : ℝ => t^k)) (‖v‖^2) +
      deriv (deriv (fun t : ℝ => t^k)) (‖w‖^2) := by
  have hφ := (unshifted_smooth (by linarith : 2 ≤ k)).2
  rw [(hφ _ (sq_nonneg _)).2,(hφ _ (sq_nonneg _)).2]
  obtain ⟨hl,hu⟩ := slab_size h hv
  have h1 : 0 < k-1 := by linarith
  have h2 : 0 < k := by linarith
  unfold lower
  rw [mul_assoc (k * (k - 1))]
  exact (mul_le_mul_of_nonneg_left (slab_power_comp hk h.large hl hu).1
    (by positivity : 0 ≤ k*(k-1))).trans (le_add_of_nonneg_right (by positivity))

theorem mixed_loss (hk : 5 ≤ k) (hr : 100 ≤ R) (v w : V)
    (hv : ‖v‖ ≤ 2*R) (hw : ‖w‖ ≤ 2*R) (he : 0 < ε) (α : ℝ) :
    -(64 * upper k) * R^(2*k-2) * singular α ε v w ≤ changeQ α ε k v w := by
  have hR : 0 < R := by linarith
  let g := fun t : ℝ => t^k
  have ht := abs_norm_sub_norm_le v w
  have hd : |‖v‖^2-‖w‖^2| ≤ 4*R*‖v-w‖ := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    first
    | exact mul_le_mul (by linarith) ht (abs_nonneg _) (by positivity)
    | rw [mul_comm]; exact mul_le_mul (by linarith) ht (abs_nonneg _) (by positivity)
  have hU := (positive_constants hk).2
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs,mul_pow,mul_pow] at h1
  have h2 := (local_penalty hk hr v w hv hw).trans
    (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hgain : 0 ≤ (deriv (deriv g) (‖v‖^2) + deriv (deriv g) (‖w‖^2)) * ‖cross v w‖^2 := by
    have hφ := (unshifted_smooth (by linarith : 2 ≤ k)).2
    have h1 : 0 < k-1 := by linarith
    have h2 : 0 < k := by linarith
    unfold g
    rw [(hφ _ (sq_nonneg _)).2,(hφ _ (sq_nonneg _)).2]
    positivity
  have hs : 0 < singular α ε v w := by unfold singular; positivity
  have hden : 0 < ‖v-w‖^2 + ε := by positivity
  rw [changeQ,pairQ,singular_factor α he,← power_scale hR,← mul_div_assoc,div_mul_eq_mul_div,
    le_div_iff₀ hden]
  unfold g at hgain
  linarith only [mul_le_mul_of_nonneg_left h2 hs.le,mul_nonneg hs.le hgain,
    mul_nonneg (by positivity : 0 ≤ upper k * R^(2*k-4) * R^2 * singular α ε v w) he.le]

end Cluster

end Landau
