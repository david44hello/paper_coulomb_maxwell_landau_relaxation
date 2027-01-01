-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Regularization

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem regular_finite_graph {n : ℕ} {γ ε : ℝ} {f : Field n}
    (h : regularForm γ ε f ≠ ⊤) : ∃ g : Flux n, InGraph f g := by
  by_contra hne
  apply h
  have hempty : IsEmpty {G : Flux n // InGraph f G} :=
    ⟨fun g => hne ⟨g.val, g.property⟩⟩
  have hcount : (0 : ℝ) < Count n := by
    change (0 : ℝ) < ((n + 2 : ℕ) : ℝ)
    exact Nat.cast_pos.mpr (by omega)
  have hquarter : (0 : ℝ) < Count n / 4 := div_pos hcount (by norm_num)
  have hcoef : ENNReal.ofReal (Count n / 4) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hquarter).ne'
  unfold regularForm
  rw [iInf_of_empty]
  exact ENNReal.mul_top hcoef

end Landau
