-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SphereData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace SphereCalculus
variable {n : ℕ} {x u v : Gas n} {q g : Field n} {b : ℝ → ℝ}
variable {ι : Type} [Fintype ι] {w : ι → Gas n}

theorem integral_zero {f : ι → ι → Field n} {F : Field n}
    (h : ∀ i j, Integrable (f i j) (πN n) ∧ (∫ y, f i j y ∂πN n) = 0)
    (he : ∀ x ∈ shell n, F x = (∑ i, ∑ j, f i j x) / (2 * (3 * Count n))) :
    (∫ x, F x ∂πN n) = 0 := by
  have hrow (i : ι) : Integrable (fun x => ∑ j, f i j x) (πN n) := by
    apply integrable_finsetSum
    intro j _
    exact (h i j).1
  have hzero (i : ι) : (∫ x, ∑ j, f i j x ∂πN n) = 0 := by
    calc
      _ = ∑ j, ∫ x, f i j x ∂πN n := by
        apply integral_finsetSum
        intro j _
        exact (h i j).1
      _ = 0 := Finset.sum_eq_zero fun j _ => (h i j).2
  have hsum : (∫ x, ∑ i, ∑ j, f i j x ∂πN n) = 0 := by
    calc
      _ = ∑ i, ∫ x, ∑ j, f i j x ∂πN n := by
        apply integral_finsetSum
        intro i _
        exact hrow i
      _ = 0 := Finset.sum_eq_zero fun i _ => hzero i
  calc
    _ = ∫ x, (∑ i, ∑ j, f i j x) / (2 * (3 * Count n)) ∂πN n := by
      apply integral_congr_ae
      filter_upwards [gas_shell n] with x hx
      exact he x hx
    _ = 0 := by rw [integral_div, hsum, zero_div]

end SphereCalculus

end Landau
