-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs
public import Landau.ShiftExtension
public import Landau.RadialDom

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

theorem power_lip (hk : 5 ≤ k) {x y T : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hX : x ≤ T) (hY : y ≤ T) :
    |deriv (fun z : ℝ => z^k) x - deriv (fun z : ℝ => z^k) y| ≤
      k*(k-1)*T^(k-2) * |x-y| := by
  have hk0 : 0 ≤ k := by linarith
  have hk1 : 0 ≤ k - 1 := by linarith
  have hk2 : 0 ≤ k - 2 := by linarith
  obtain ⟨hs, hp⟩ := unshifted_smooth (k := k) (by linarith)
  have hc : ContDiff ℝ 1 (deriv (fun z : ℝ => z^k)) := by
    have hs' : ContDiff ℝ (1 + 1) (fun z : ℝ => z^k) := by
      rw [one_add_one_eq_two]
      exact hs
    rw [contDiff_succ_iff_deriv] at hs'
    first
    | exact hs'.2.2
    | exact hs'.2
  have hd : Differentiable ℝ (deriv (fun z : ℝ => z^k)) :=
    hc.differentiable one_ne_zero
  have hb : ∀ t ∈ Icc (0 : ℝ) T,
      ‖deriv (deriv (fun z : ℝ => z^k)) t‖ ≤ k*(k-1)*T^(k-2) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hnn : 0 ≤ k * (k - 1) * t ^ (k - 2) := by positivity
    rw [Real.norm_eq_abs, (hp t ht0).2, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht0 ht.2 hk2) (mul_nonneg hk0 hk1)
  have hx' : x ∈ Icc (0 : ℝ) T := ⟨hx, hX⟩
  have hy' : y ∈ Icc (0 : ℝ) T := ⟨hy, hY⟩
  have h := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => hd t) hb hy' hx'
  simpa only [Real.norm_eq_abs, abs_sub_comm] using h

end Cluster

end Landau
