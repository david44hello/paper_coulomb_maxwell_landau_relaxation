-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Geometry
public import Landau.Balance

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

def Pancake (α k : ℝ) : Prop :=
  ∃ C c R₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < R₀ ∧
    ∀ R : ℝ, R₀ ≤ R → ∀ n : ℕ, 64 * R^2 ≤ Count n →
      ∃ F : Field n, ContDiff ℝ ∞ F ∧ (∀ x ∈ shell n, 0 < F x) ∧
        Good F ∧ Capped (πN n) F 1 ∧ h (πN n) F ≤ 1 ∧
        moment (πN n) F k ≤ C ∧ production (-2-α) F ≤ ENNReal.ofReal C ∧
        ∀ S : Flow n, Canonical (-2-α) S →
          let J := ∫ x, F x * drift (-2-α) 0 (fun s => s^k) x ∂πN n
          HasDerivWithinAt (fun t => moment (πN n) (S t F) k) J (Ici 0) 0 ∧
          c * R^(2*α*(k-kStar α)/(2+α)) ≤ J

end Landau
