-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

private lemma band_log_arg {N : ℝ} (hn : 100 ≤ N) (s : ℝ) :
    1 - (s + s / (N - 1)) / (3 * N) =
      (3 * (N - 1) - s) / (3 * (N - 1)) := by
  have hN : 0 < N := by linarith
  have hN1 : 0 < N - 1 := by linarith
  field_simp [hN.ne', hN1.ne'] <;> ring

private lemma band_exp_compare {a b D M B : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hD : 0 < D) (hM : 0 ≤ M)
    (hbound : M * (b - a) ≤ 20 * a) :
    exp (-20) * exp (B + M * log (b / D)) ≤ exp (B + M * log (a / D)) ∧
    exp (B + M * log (a / D)) ≤ exp (B + M * log (b / D)) := by
  have hb : 0 < b := ha.trans_le hab
  have hlog : log b - log a ≤ (b - a) / a := by
    rw [← Real.log_div hb.ne' ha.ne', sub_div, div_self ha.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hb ha)
  have hscaled : M * (log b - log a) ≤ 20 := by
    refine (mul_le_mul_of_nonneg_left hlog hM).trans ?_
    rw [← mul_div_assoc]
    exact (div_le_iff₀ ha).2 hbound
  have hmono : M * log a ≤ M * log b :=
    mul_le_mul_of_nonneg_left (Real.log_le_log ha hab) hM
  rw [mul_sub] at hscaled
  rw [← Real.exp_add, Real.log_div hb.ne' hD.ne', Real.log_div ha.ne' hD.ne']
  simp only [Real.exp_le_exp, mul_sub]
  constructor
  · linarith only [hscaled]
  · linarith only [hmono]

theorem band_density (hn : 100 ≤ Count n) {v : V} (hv : v ∈ band (Count n)) :
    exp (-20) * densAt n (2*Count n) ≤ bulkDensity n v ∧
    bulkDensity n v ≤ densAt n (2*Count n) := by
  have hs : 2 * Count n ≤ ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 < 2 * Count n + 5 := hv
  have ha : 0 < 3 * (Count n - 1) - ‖v‖ ^ 2 := by
    linarith only [hn, hs.2]
  have hD : 0 < 3 * (Count n - 1) := by
    linarith only [hn]
  have hM : 0 ≤ (3 * (Count n - 1) - 5) / 2 := by
    linarith only [hn]
  have hp := div_pos ha hD
  rw [← band_log_arg hn (‖v‖ ^ 2)] at hp
  have hcut : ‖v‖ ^ 2 + ‖v‖ ^ 2 / (Count n - 1) < 3 * Count n := by
    exact (div_lt_one (show 0 < 3 * Count n by linarith only [hn])).mp
      (sub_pos.mp hp)
  unfold bulkDensity densAt Peel.dim
  rw [if_pos hcut, band_log_arg hn (‖v‖ ^ 2), band_log_arg hn (2 * Count n)]
  refine band_exp_compare ha ?_ hD hM ?_
  · linarith only [hs.1]
  · calc
      _ ≤ (3 * (Count n - 1) - 5) / 2 * 5 :=
        mul_le_mul_of_nonneg_left (by linarith only [hs.2]) hM
      _ ≤ _ := by linarith only [hn, hs.2]

end Sharp

end Landau
