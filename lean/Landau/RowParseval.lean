-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Frame

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem orthogonal_energy (C : Spectrum) (z : V) :
    ‖z‖ ^ 2 = inner ℝ (C.e 0) z ^ 2 + inner ℝ (C.e 1) z ^ 2 +
      inner ℝ (C.e 2) z ^ 2 := by
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ V := by
    rw [Fintype.card_fin]
    exact finrank_euclideanSpace_fin.symm
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range C.e) :=
    (C.ortho.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge
  have h := (OrthonormalBasis.mk C.ortho hspan).sum_sq_inner_right z
  simp only [OrthonormalBasis.coe_mk, Fin.sum_univ_three] at h
  exact h.symm

end Landau
