-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelTerms

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Peel

variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ}

private lemma cross_linear_right (v y z : V) (a b : ℝ) :
    cross v (a • y + b • z) = a • cross v y + b • cross v z := by
  have h : (v.ofLp ⨯₃ (a • y.ofLp + b • z.ofLp)) =
      a • (v.ofLp ⨯₃ y.ofLp) + b • (v.ofLp ⨯₃ z.ofLp) := by
    rw [map_add, map_smul, map_smul]
  exact congrArg (WithLp.toLp 2) h

private lemma grad_product_at {w : Field n}
    (hu : Differentiable ℝ u) (hw : Differentiable ℝ w)
    (x : Gas n) (i : Idx n) :
    grad (fun v => u v * w v) x i =
      w x • grad u x i + u x • grad w x i := by
  have hd : fderiv ℝ (fun v => u v * w v) x = _ :=
    fderiv_mul (hu x) (hw x)
  ext a
  change fderiv ℝ (fun v => u v * w v) x
      (Pi.single i (EuclideanSpace.single a 1)) =
    w x * fderiv ℝ u x (Pi.single i (EuclideanSpace.single a 1)) +
    u x * fderiv ℝ w x (Pi.single i (EuclideanSpace.single a 1))
  rw [hd]
  exact add_comm
    (u x * fderiv ℝ w x (Pi.single i (EuclideanSpace.single a 1)))
    (w x * fderiv ℝ u x (Pi.single i (EuclideanSpace.single a 1)))

theorem rotation_product {w : Field n} (hu : Differentiable ℝ u) (hw : Differentiable ℝ w)
    (i j : Idx n) (x : Gas n) :
    rotation (fun v => u v * w v) i j x =
      w x • rotation u i j x + u x • rotation w i j x := by
  unfold rotation
  rw [grad_product_at hu hw x i, grad_product_at hu hw x j,
    add_sub_add_comm, ← smul_sub, ← smul_sub]
  exact cross_linear_right _ _ _ _ _

end Peel

end Landau
