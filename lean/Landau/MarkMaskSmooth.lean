-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkSmooth

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem slow_smooth {n : ℕ} {L : ℝ} {ψ : ℝ → ℝ} (hc : MarkCut L ψ)
    (J : Finset (Idx n)) : ContDiff ℝ ∞ (slowMask ψ J) := by
  suffices h : ∀ s : Finset (Idx n),
      ContDiff ℝ ∞ (fun x : Gas n => ∏ i ∈ s, ψ (‖x i‖ ^ 2)) from
    h Jᶜ
  intro s
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.prod_empty]
      exact contDiff_const
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      have hp : ContDiff ℝ ∞ (fun x : Gas n => x i) :=
        (ContinuousLinearMap.proj i : Gas n →L[ℝ] V).contDiff
      have hf : ContDiff ℝ ∞ (fun x : Gas n => ψ (‖x i‖ ^ 2)) :=
        hc.smooth.comp (hp.norm_sq (𝕜 := ℝ))
      exact hf.mul ih

theorem mark_slow_range {n : ℕ} {L : ℝ} {ψ : ℝ → ℝ} (hc : MarkCut L ψ)
    (J : Finset (Idx n)) (x : Gas n) : slowMask ψ J x ∈ Icc (0:ℝ) 1 := by
  suffices h : ∀ s : Finset (Idx n),
      (∏ i ∈ s, ψ (‖x i‖ ^ 2)) ∈ Icc (0:ℝ) 1 from
    h Jᶜ
  intro s
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      have hb := hc.between (‖x i‖ ^ 2)
      constructor
      · exact mul_nonneg hb.1 ih.1
      · calc
          ψ (‖x i‖ ^ 2) * (∏ j ∈ s, ψ (‖x j‖ ^ 2))
              ≤ 1 * (∏ j ∈ s, ψ (‖x j‖ ^ 2)) :=
                mul_le_mul_of_nonneg_right hb.2 ih.1
          _ = ∏ j ∈ s, ψ (‖x j‖ ^ 2) := one_mul _
          _ ≤ 1 := ih.2

end Landau
