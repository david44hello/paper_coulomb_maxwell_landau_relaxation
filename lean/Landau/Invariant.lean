-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.FlatMeasure
public import Landau.TurnEnergy
public import Landau.TurnLinear
public import Landau.RadialCommute

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
variable {n : ℕ}

theorem turn_invariant (i j : Idx n) (k : Fin 3) (t : ℝ) :
    MeasurePreserving (turn i j k t) (πN n) (πN n) := by
  have he (x : Gas n) : energy (turn i j k t x) = energy x := by
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using
      turn_energy i j k (2*t) x (spin_norm k (2*t))
  obtain ⟨ha,hs⟩ := turn_linear i j k t
  obtain ⟨I,hI⟩ := isometry_of_linear_energy _ ha hs he
  exact invariant_map _ (turn_radial i j k t hs he) (gas_gaussian_invariant _ I hI)

theorem smooth_turn (i j : Idx n) (k : Fin 3) :
    ContDiff ℝ 1 (fun p : ℝ × Gas n => turn i j k p.1 p.2) := by
  let A : V →ₗ[ℝ] V :=
    { toFun := cross (axis k)
      map_add' := by
        intro x y
        unfold cross
        change WithLp.toLp 2 (crossProduct (axis k).ofLp (x.ofLp + y.ofLp)) = _
        rw [map_add]
        rfl
      map_smul' := by
        intro c x
        unfold cross
        change WithLp.toLp 2 (crossProduct (axis k).ofLp (c • x.ofLp)) = _
        rw [map_smul]
        rfl }
  have ha : ContDiff ℝ 1 (cross (axis k)) := A.toContinuousLinearMap.contDiff
  have hp : ContDiff ℝ 1 (pushPair i j) := by
    apply contDiff_pi.mpr
    intro r
    by_cases hi : i = r <;> by_cases hj : j = r <;>
      simp [pushPair,Pi.single_apply,hi,hj,Ne.symm,eq_comm] <;> fun_prop
  unfold turn spin
  fun_prop

end Landau
