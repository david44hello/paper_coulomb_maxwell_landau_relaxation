-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.StepData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace TimeStep
variable {n : ℕ} {Q : Field n → ℝ≥0∞} {S : Flow n} {f g u v : Field n} {h t s : ℝ}
variable {A : ℝ → Field n → ℝ≥0∞} {U : ℝ → Flow n}

theorem finite_grid (D : ℕ → ℝ → ℝ) (m : ℕ) {η : ℝ} (he : 0 < η)
    (ht : ∀ k, Tendsto (D k) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ k ≤ m, D k ε < η := by
  have hlt (k : ℕ) : ∀ᶠ ε in 𝓝[>] (0:ℝ), D k ε < η :=
    (ht k).eventually (gt_mem_nhds he)
  induction m with
  | zero =>
    refine (hlt 0).mono ?_
    intro ε hε k hk
    have h : k = 0 := by omega
    subst k
    exact hε
  | succ m ih =>
    refine (ih.and (hlt (m + 1))).mono ?_
    intro ε hε k hk
    rcases lt_or_eq_of_le hk with hkm | hkm
    · exact hε.1 k (Nat.le_of_lt_succ hkm)
    · subst k
      exact hε.2

end TimeStep

end Landau
