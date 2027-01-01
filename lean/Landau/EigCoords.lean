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

theorem coordinates (sp : Spectral M x e d) :
    (∀ i, M x (e i) (e i) = d i) ∧
    ∀ i j, i ≠ j → M x (e i) (e j) = 0 := by
  constructor
  · intro i
    rw [sp.2 i (e i), real_inner_self_eq_norm_sq,
      e.orthonormal.norm_eq_one i, one_pow, mul_one]
  · intro i j hij
    rw [sp.2 i (e j), e.orthonormal.inner_eq_zero hij, mul_zero]

end Variation

end Landau
