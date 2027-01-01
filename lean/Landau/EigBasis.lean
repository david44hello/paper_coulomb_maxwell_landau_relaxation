-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.VariationData

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace Variation
variable {n : ℕ} {x : Gas n} {M : Forms3 n} {e : Frame3} {d : Fin 3 → ℝ}
variable {a b c r s h L : Field n}

theorem basis {T : V →ₗ[ℝ] V} (hT : T.IsSymmetric)
    (hm : ∀ v w, inner ℝ (T v) w = M x v w) :
    ∃ e d, Spectral M x e d := by
  have hdim : Module.finrank ℝ V = 3 := by
    simp [V, finrank_euclideanSpace_fin]
  refine ⟨hT.eigenvectorBasis hdim, hT.eigenvalues hdim,
    hT.eigenvalues_antitone hdim, ?_⟩
  intro i w
  rw [← hm, hT.apply_eigenvectorBasis]
  simp [real_inner_smul_left]

end Variation

end Landau
