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

private lemma cut_smooth (hc : MarkCut 1 ψ) (N : ℝ) :
    ContDiff ℝ ∞ (cut ψ N) := by
  have h₁ : ContDiff ℝ ∞ (fun s : ℝ => 2*N+2-s) := by
    fun_prop
  have h₂ : ContDiff ℝ ∞ (fun s : ℝ => s-2*N-2) := by
    fun_prop
  exact (hc.smooth.comp h₁).mul (hc.smooth.comp h₂)

private lemma cut_outside (hc : MarkCut 1 ψ) (N : ℝ) (v : V)
    (hv : v ∉ band N) :
    bump ψ N v = 0 ∧ deriv (cut ψ N) (‖v‖^2) = 0 := by
  change ¬ (2*N ≤ ‖v‖^2 ∧ ‖v‖^2 < 2*N+5) at hv
  have he : cut ψ N =ᶠ[𝓝 (‖v‖^2)] (fun _ => (0 : ℝ)) := by
    by_cases hl : 2*N ≤ ‖v‖^2
    · have hu : 2*N+5 ≤ ‖v‖^2 :=
        le_of_not_gt (fun h => hv ⟨hl, h⟩)
      have hu' : 2*N+4 < ‖v‖^2 := by linarith
      filter_upwards [Ioi_mem_nhds hu'] with s hs
      change 2*N+4 < s at hs
      change cut ψ N s = 0
      rw [cut, hc.zero (s-2*N-2) (by linarith), mul_zero]
    · have hl' : ‖v‖^2 < 2*N := lt_of_not_ge hl
      filter_upwards [Iio_mem_nhds hl'] with s hs
      change s < 2*N at hs
      change cut ψ N s = 0
      rw [cut, hc.zero (2*N+2-s) (by linarith), zero_mul]
  refine ⟨he.eq_of_nhds, ?_⟩
  rw [he.deriv_eq]
  simp

private lemma cut_slope (hc : MarkCut 1 ψ) (N s : ℝ) :
    |deriv (cut ψ N) s| ≤ 4 := by
  have hdψ : ∀ t : ℝ, HasDerivAt ψ (deriv ψ t) t :=
    fun t => (hc.smooth.differentiable (by simp) t).hasDerivAt
  have hb : ∀ t : ℝ, |ψ t| ≤ 1 := by
    intro t
    rw [abs_of_nonneg (hc.between t).1]
    exact (hc.between t).2
  have hd : ∀ t : ℝ, |deriv ψ t| ≤ 2 := by
    intro t
    simpa using hc.slope t
  have hid : HasDerivAt (fun t : ℝ => t) 1 s := hasDerivAt_id s
  have hl : HasDerivAt (fun t : ℝ => 2*N+2-t) (-1) s :=
    hid.const_sub (2*N+2)
  have hr : HasDerivAt (fun t : ℝ => t-2*N-2) 1 s :=
    (hid.sub_const (2*N)).sub_const 2
  have h₁ : HasDerivAt (fun t : ℝ => ψ (2*N+2-t))
      (deriv ψ (2*N+2-s) * (-1)) s :=
    (hdψ (2*N+2-s)).comp s hl
  have h₂ : HasDerivAt (fun t : ℝ => ψ (t-2*N-2))
      (deriv ψ (s-2*N-2) * 1) s :=
    (hdψ (s-2*N-2)).comp s hr
  have he : deriv (cut ψ N) s =
      (deriv ψ (2*N+2-s) * (-1)) * ψ (s-2*N-2) +
        ψ (2*N+2-s) * (deriv ψ (s-2*N-2) * 1) :=
    (h₁.mul h₂).deriv
  rw [he]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_neg, abs_one, mul_one]
  calc
    _ ≤ 2 * 1 + 1 * 2 :=
      add_le_add
        (mul_le_mul (hd _) (hb _) (abs_nonneg _) (by norm_num))
        (mul_le_mul (hb _) (hd _) (abs_nonneg _) (by norm_num))
    _ = 4 := by norm_num

theorem cut_bounds (hc : MarkCut 1 ψ) (N : ℝ) :
    ContDiff ℝ ∞ (cut ψ N) ∧ ContDiff ℝ ∞ (bump ψ N) ∧
    (∀ v, bump ψ N v ∈ Icc (0:ℝ) 1) ∧ (∀ v ∈ core N, bump ψ N v = 1) ∧
    (∀ v ∉ band N, bump ψ N v = 0 ∧ deriv (cut ψ N) (‖v‖^2) = 0) ∧
    (∀ s, |deriv (cut ψ N) s| ≤ 4) := by
  have hs := cut_smooth hc N
  have hsq : ContDiff ℝ ∞ (fun v : V => ‖v‖^2) := by
    exact contDiff_norm_sq ℝ
  refine ⟨hs, hs.comp hsq, ?_, ?_, cut_outside hc N, cut_slope hc N⟩
  · intro v
    obtain ⟨ha, ha'⟩ := hc.between (2*N+2-‖v‖^2)
    obtain ⟨hb, hb'⟩ := hc.between (‖v‖^2-2*N-2)
    unfold bump cut
    exact ⟨mul_nonneg ha hb,
      (mul_le_mul ha' hb' hb zero_le_one).trans (by norm_num)⟩
  · intro v hv
    change 2*N+1 ≤ ‖v‖^2 ∧ ‖v‖^2 < 2*N+3 at hv
    obtain ⟨hl, hu⟩ := hv
    rw [bump, cut, hc.one (2*N+2-‖v‖^2) (by linarith),
      hc.one (‖v‖^2-2*N-2) (by linarith), one_mul]

end Sharp

end Landau
