-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem charge_bound {m D T M A C R B p q Q' : ℝ≥0∞}
    (he : R * q ≤ A * p + C * B + m)
    (hprod : M * p ≤ 4*D) (ht : M * B ≤ 4*T) (hq : M * q = Q') :
    R * Q' ≤ (A*4)*D + (C*4)*T + m*M := by
  calc
    R * Q' = M * (R * q) := by rw [← hq, mul_left_comm R M]
    _ ≤ M * (A * p + C * B + m) :=
      mul_le_mul le_rfl he bot_le bot_le
    _ = A * (M * p) + C * (M * B) + m * M := by ring
    _ ≤ A * (4 * D) + C * (4 * T) + m * M :=
      add_le_add
        (add_le_add (mul_le_mul le_rfl hprod bot_le bot_le)
          (mul_le_mul le_rfl ht bot_le bot_le)) le_rfl
    _ = (A*4)*D + (C*4)*T + m*M := by ring

end Landau
