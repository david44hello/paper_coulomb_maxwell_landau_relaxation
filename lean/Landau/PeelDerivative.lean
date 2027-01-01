-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelTerms
public import Landau.AffineShell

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

private def fillLinear (r : Frame A k) (a : Data A) : Gas k →ₗ[ℝ] Gas n where
  toFun y j := if j ∈ A then 0 else √(variance k a) • y (r.back j)
  map_add' y z := by
    funext j
    by_cases hj : j ∈ A <;> simp [hj, smul_add]
  map_smul' c y := by
    funext j
    by_cases hj : j ∈ A <;> simp [hj, smul_smul, mul_comm]

private lemma fill_decomp (r : Frame A k) (a : Data A) :
    fill r a = fun y => fill r a 0 + (fillLinear r a).toContinuousLinearMap y := by
  funext y j
  change fill r a y j = fill r a 0 j +
    (if j ∈ A then (0 : V) else √(variance k a) • y (r.back j))
  by_cases hj : j ∈ A <;> simp [fill, hj]

theorem Frame.fill_smooth (r : Frame A k) (a : Data A) : ContDiff ℝ ∞ (fill r a) := by
  rw [fill_decomp r a]
  have hc : ContDiff ℝ ∞ (fun _ : Gas k => fill r a 0) := contDiff_const
  exact hc.add (fillLinear r a).toContinuousLinearMap.contDiff

private lemma fill_hasFDerivAt (r : Frame A k) (a : Data A) (x : Gas k) :
    HasFDerivAt (fill r a) (fillLinear r a).toContinuousLinearMap x := by
  rw [fill_decomp r a]
  exact (fillLinear r a).toContinuousLinearMap.hasFDerivAt.const_add (fill r a 0)

private lemma fillLinear_single (r : Frame A k) (a : Data A) (i : Idx k) (z : V) :
    (fillLinear r a).toContinuousLinearMap (Pi.single i z) =
      √(variance k a) • (Pi.single (r.inc i) z : Gas n) := by
  funext j
  change (if j ∈ A then (0 : V) else
    √(variance k a) • (Pi.single i z : Gas k) (r.back j)) =
      √(variance k a) • (Pi.single (r.inc i) z : Gas n) j
  by_cases h : j = r.inc i
  · subst j
    simp [r.outside i, r.left i]
  · rw [Pi.single_eq_of_ne h, smul_zero]
    by_cases hj : j ∈ A
    · rw [if_pos hj]
    · have hb : r.back j ≠ i := by
        intro he
        exact h ((r.right j hj).symm.trans (congrArg r.inc he))
      rw [if_neg hj, Pi.single_eq_of_ne hb, smul_zero]

private lemma fill_grad_at (r : Frame A k) (a : Data A) (u : Field n)
    (hu : Differentiable ℝ u) (x : Gas k) (i : Idx k) :
    grad (u ∘ fill r a) x i =
      √(variance k a) • grad u (fill r a x) (r.inc i) := by
  have hc : fderiv ℝ (u ∘ fill r a) x =
      (fderiv ℝ u (fill r a x)).comp (fillLinear r a).toContinuousLinearMap :=
    ((hu (fill r a x)).hasFDerivAt.comp x (fill_hasFDerivAt r a x)).fderiv
  ext l
  change fderiv ℝ (u ∘ fill r a) x (Pi.single i (EuclideanSpace.single l 1)) =
    √(variance k a) •
      (fderiv ℝ u (fill r a x) (Pi.single (r.inc i) (EuclideanSpace.single l 1)))
  rw [hc, ContinuousLinearMap.comp_apply, fillLinear_single, map_smul]

private lemma fill_cross_smul_swap (c : ℝ) (v w : V) :
    cross v (c • w) = cross (c • v) w := by
  change WithLp.toLp 2 (v.ofLp ⨯₃ (c • w.ofLp)) =
    WithLp.toLp 2 ((c • v.ofLp) ⨯₃ w.ofLp)
  simp only [map_smul, LinearMap.smul_apply]

theorem Frame.fill_rotation (r : Frame A k) (a : Data A) (u : Field n)
    (hu : Differentiable ℝ u) (x : Gas k) (i j : Idx k) :
    rotation (u ∘ fill r a) i j x = rotation u (r.inc i) (r.inc j) (fill r a x) := by
  have hd : fill r a x (r.inc i) - fill r a x (r.inc j) =
      √(variance k a) • (x i - x j) := by
    rw [r.fill_at a x i, r.fill_at a x j, smul_sub]
    abel
  unfold rotation
  rw [fill_grad_at r a u hu x i, fill_grad_at r a u hu x j, hd,
    ← smul_sub, fill_cross_smul_swap]

end Peel

end Landau
