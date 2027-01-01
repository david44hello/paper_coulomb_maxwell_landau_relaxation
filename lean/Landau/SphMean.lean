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

theorem axes_mean (e : Fin 3 → V) (p : Ax n) : ZeroMean (axes n e p) := by
  have hp := count_pos n
  unfold ZeroMean axes axisStep center
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rw [show (↑(n+2 : ℕ) : ℝ) = Count n from rfl, mul_inv_cancel₀ hp.ne', one_smul, sub_self]

end SphereCalculus

end Landau
