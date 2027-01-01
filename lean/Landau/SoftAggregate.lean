-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftTerms

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

theorem aggregate_bound {b : ℝ} (hb : 0 ≤ b)
    {G : Idx n → Idx n → Field n} (hi : ∀ i j, Integrable (G i j) (πN n))
    (hz : ∀ i j, (∫ x, G i j x ∂πN n) = 0) :
    Integrable (aggregate b G) (πN n) ∧ (∫ x, aggregate b G x ∂πN n) = 0 := by
  have hrow (i : Idx n) :
      Integrable (fun x => ∑ j, G i j x) (πN n) := by
    apply integrable_finsetSum
    intro j _
    exact hi i j
  have hsum :
      Integrable (fun x => ∑ i, ∑ j, G i j x) (πN n) := by
    apply integrable_finsetSum
    intro i _
    exact hrow i
  have hzero (i : Idx n) :
      (∫ x, ∑ j, G i j x ∂πN n) = 0 := by
    rw [integral_finsetSum]
    · simp only [hz, Finset.sum_const_zero]
    · intro j _
      exact hi i j
  constructor
  · exact hsum.const_mul b
  · unfold aggregate
    rw [integral_const_mul, integral_finsetSum]
    · simp only [hzero, Finset.sum_const_zero, mul_zero]
    · intro i _
      exact hrow i

end Soft

end Landau
