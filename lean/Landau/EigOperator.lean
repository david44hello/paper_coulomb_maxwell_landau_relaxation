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

theorem operator (hm : SymmetricFamily M) (x : Gas n) :
    ∃ T : V →ₗ[ℝ] V, T.IsSymmetric ∧ ∀ v w, inner ℝ (T v) w = M x v w := by
  have hsym := hm.2.1 x
  have hadd := hm.2.2.2.1 x
  have hsmul := hm.2.2.2.2 x
  let f (v : V) : V →ₗ[ℝ] ℝ :=
    { toFun := fun w => M x w v
      map_add' := fun a b => hadd a b v
      map_smul' := fun t a => hsmul t a v }
  let u (v : V) : V :=
    (InnerProductSpace.toDual ℝ V).symm (f v).toContinuousLinearMap
  have hu (v w : V) : inner ℝ (u v) w = M x v w := by
    rw [hsym v w]
    have he : InnerProductSpace.toDual ℝ V (u v) = (f v).toContinuousLinearMap :=
      (InnerProductSpace.toDual ℝ V).apply_symm_apply _
    exact DFunLike.congr_fun he w
  have hext (a b : V) (hab : ∀ w : V, inner ℝ a w = inner ℝ b w) :
      a = b := by
    have hz : inner ℝ (a - b) (a - b) = 0 := by
      rw [inner_sub_left, hab (a - b), sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
  let T : V →ₗ[ℝ] V :=
    { toFun := u
      map_add' := by
        intro a b
        apply hext
        intro w
        rw [inner_add_left, hu, hu, hu, hadd]
      map_smul' := by
        intro t a
        change u (t • a) = t • u a
        apply hext
        intro w
        rw [real_inner_smul_left, hu, hu, hsmul] }
  refine ⟨T, ?_, hu⟩
  intro v w
  change inner ℝ (u v) w = inner ℝ v (u w)
  calc
    inner ℝ (u v) w = M x v w := hu v w
    _ = M x w v := hsym v w
    _ = inner ℝ (u w) v := (hu w v).symm
    _ = inner ℝ v (u w) := real_inner_comm _ _

end Variation

end Landau
