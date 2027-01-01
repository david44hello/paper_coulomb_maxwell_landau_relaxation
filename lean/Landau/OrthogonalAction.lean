-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BaseRows

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

/-- Apply an operator on particle labels to each of the three spatial coordinates. -/
abbrev ParticleOp (n : ℕ) := Row n →L[ℝ] Row n

def act (U : ParticleOp n) (x : Gas n) : Gas n :=
  fun i => WithLp.toLp 2 (fun k => U (WithLp.toLp 2 (fun j => x j k)) i)

def rowMatrix (x : Gas n) (k : Fin 3) : Row n := WithLp.toLp 2 fun i => x i k

def labelOrthogonal (U : ParticleOp n) : Prop :=
  (∀ z, ‖U z‖ = ‖z‖) ∧ (∀ z, (∑ i, U z i) = ∑ i, z i)

theorem act_row (U : ParticleOp n) (x : Gas n) (k : Fin 3) :
    rowMatrix (act U x) k = U (rowMatrix x k) := by
  ext i
  rfl

theorem row_decomp (x : Gas n) (e : V) :
    spatialRow x e = ∑ k, e k • rowMatrix x k := by
  ext i
  simp [spatialRow,rowMatrix,PiLp.inner_apply,RCLike.inner_apply,mul_comm]

theorem act_spatial (U : ParticleOp n) (x : Gas n) (e : V) :
    spatialRow (act U x) e = U (spatialRow x e) := by
  rw [row_decomp,row_decomp]
  simp only [act_row,map_sum,map_smul]

theorem act_linear (U : ParticleOp n) (x y : Gas n) (t : ℝ) :
    act U (x+t • y) = act U x + t • act U y := by
  have he (k) : rowMatrix (x+t • y) k = rowMatrix x k + t • rowMatrix y k := by
    ext i
    rfl
  funext i
  ext k
  change U (rowMatrix (x + t • y) k) i =
    (U (rowMatrix x k) + t • U (rowMatrix y k)) i
  rw [he,map_add,map_smul]

end Landau
