-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PrincipalAxesDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace PrincipalAxes

variable {n : ℕ} {x : Gas n} {z e : V} {a : ℝ}

private def gramLinear (x : Gas n) : V →ₗ[ℝ] V where
  toFun := gram x
  map_add' u v := by
    simp only [gram, inner_add_left, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    change gram x (c • u) = c • gram x u
    simp [gram, inner_smul_left, Finset.smul_sum, mul_smul]

private theorem gramLinear_symmetric (x : Gas n) :
    (gramLinear x).IsSymmetric := by
  intro u v
  change inner ℝ (gram x u) v = inner ℝ u (gram x v)
  rw [real_inner_comm]
  simp only [gram, inner_sum, inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem ordered_basis (x : Gas n) :
    ∃ (e : Fin 3 → V) (d : Fin 3 → ℝ), Orthonormal ℝ e ∧ Antitone d ∧
      ∀ j, gram x (e j) = d j • e j := by
  have hT := gramLinear_symmetric x
  have hdim : Module.finrank ℝ V = 3 :=
    finrank_euclideanSpace_fin
  refine ⟨hT.eigenvectorBasis hdim, hT.eigenvalues hdim,
    (hT.eigenvectorBasis hdim).orthonormal,
    hT.eigenvalues_antitone hdim, ?_⟩
  intro j
  exact hT.apply_eigenvectorBasis hdim j

end PrincipalAxes

end Landau
