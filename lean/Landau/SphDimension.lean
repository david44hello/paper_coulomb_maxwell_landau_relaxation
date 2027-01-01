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

theorem axis_dimension (e : Fin 3 → V) (he : Orthonormal ℝ e)
    (hp : ∀ i : Idx n, ∀ a : V, ∀ z : Gas n, dot (axisStep i a) z = inner ℝ a (center z i))
    (hz : ∀ p, ZeroMean (axes n e p)) :
    ∑ p, dot (axes n e p) (axes n e p) = 3 * (Count n - 1) := by
  have hp' : ∀ p, dot (axes n e p) (axes n e p) = 1 - (Count n)⁻¹ := by
    intro p
    rw [show axes n e p = axisStep p.2 (e p.1) from rfl, hp]
    have hz' : ∑ i, axisStep (n := n) p.2 (e p.1) i = 0 := hz p
    unfold center
    rw [hz',smul_zero,sub_zero]
    simp [axisStep,center,inner_sub_right,real_inner_smul_right,
      he.1]
  simp only [hp',Finset.sum_const, Finset.card_univ, Ax, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hp := count_pos n
  change 3 * Count n * (1 - (Count n)⁻¹) = _
  field_simp

end SphereCalculus

end Landau
