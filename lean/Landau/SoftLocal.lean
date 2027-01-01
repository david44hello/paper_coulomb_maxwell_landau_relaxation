-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftTerms
public import Landau.SoftYoungPoint
public import Landau.RadialOperator

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

theorem pair_boundary {u : Field n} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ 2 φ)
    (γ : ℝ) (he : 0 < ε) (x : Gas n) (i j : Idx n) :
    (∑ a, Count n * along (pairDirection i j a) (tested γ ε φ u i j a) x) =
      u x ^ 2 * pairQ γ ε φ (x i) (x j) +
      2 * softCoeff γ ε i j x * u x * (∑ a, rotation u i j x a * pairTest φ (x i) (x j) a) := by
  let Y := pairDirection i j
  let w := softCoeff γ ε i j x
  let d := fun a => along (Y a) (along (Y a) (radial φ)) x
  have hpoint (a) : Count n * along (Y a) (tested γ ε φ u i j a) x =
      u x ^ 2 * w * (Count n * d a) +
      (2*w*u x) * (rotation u i j x a * pairTest φ (x i) (x j) a) := by
    rw [← mul_assoc (2*w*u x)]
    exact local_by_parts hu hφ γ he i j a x
  change (∑ a, Count n * along (Y a) (tested γ ε φ u i j a) x) = _
  simp_rw [hpoint]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
  have heq : w * (∑ a, d a) = pairQ γ ε φ (x i) (x j) / Count n :=
    pair_second hφ i j x
  have he' := (eq_div_iff (count_pos n).ne').mp heq
  rw [← he']
  unfold w
  ring

end Soft

end Landau
