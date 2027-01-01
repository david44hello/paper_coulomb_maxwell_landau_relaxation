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

theorem expand (hm : SymmetricFamily M) (e : Frame3) (x : Gas n) (u v : V) :
    M x u v = ∑ i, inner ℝ (e i) u * M x (e i) v := by
  let f : V →ₗ[ℝ] ℝ :=
    { toFun := fun w => M x w v
      map_add' := fun a b => hm.2.2.2.1 x a b v
      map_smul' := fun t a => hm.2.2.2.2 x t a v }
  change f u = ∑ i, inner ℝ (e i) u * f (e i)
  simpa only [map_sum, map_smul, OrthonormalBasis.repr_apply_apply,
    smul_eq_mul] using (congrArg f (e.sum_repr u)).symm

end Variation

end Landau
