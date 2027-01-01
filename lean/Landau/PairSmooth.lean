-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SquareFields

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem direction_smooth {n : ℕ} (i j : Idx n) (k : Fin 3) :
    ContDiff ℝ ∞ (pairDirection i j k) := by
  let S (a : Idx n) : V →ₗ[ℝ] Gas n :=
    { toFun := fun v => Pi.single a v
      map_add' := by
        intro u v
        funext b
        by_cases h : b = a
        · subst b
          simp
        · simp [Pi.single_eq_of_ne h]
      map_smul' := by
        intro c v
        funext b
        by_cases h : b = a
        · subst b
          simp
        · simp [Pi.single_eq_of_ne h] }
  let C : V →ₗ[ℝ] V :=
    { toFun := cross (axis k)
      map_add' := by
        intro u v
        change WithLp.toLp 2 ((axis k).ofLp ⨯₃ (u.ofLp + v.ofLp)) =
          WithLp.toLp 2 (((axis k).ofLp ⨯₃ u.ofLp) + ((axis k).ofLp ⨯₃ v.ofLp))
        rw [map_add]
      map_smul' := by
        intro c v
        change WithLp.toLp 2 ((axis k).ofLp ⨯₃ (c • v.ofLp)) =
          WithLp.toLp 2 (c • ((axis k).ofLp ⨯₃ v.ofLp))
        rw [map_smul] }
  let P (a : Idx n) : Gas n →ₗ[ℝ] V := LinearMap.proj a
  let L : Gas n →ₗ[ℝ] Gas n :=
    (S i - S j).comp (C.comp (P i - P j))
  change ContDiff ℝ ∞ (L : Gas n → Gas n)
  exact L.toContinuousLinearMap.contDiff

end Landau
