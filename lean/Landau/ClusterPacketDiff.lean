-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

private theorem packet_differentiable {f : V → ℝ} (hf : Differentiable ℝ f)
    (B : Finset (Idx n)) : Differentiable ℝ (packet B f) := by
  change Differentiable ℝ (fun y : Gas n => ∏ j ∈ B, f (y j))
  induction B using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiable_const _
  | @insert j B hj ih =>
    simp only [Finset.prod_insert hj]
    have hp : Differentiable ℝ (fun y : Gas n => y j) := by
      fun_prop
    exact (hf.comp hp).mul ih

private theorem packet_line_constant {f : V → ℝ} {B : Finset (Idx n)}
    {i : Idx n} (hi : i ∉ B) (x : Gas n) (w : V) (t : ℝ) :
    packet B f (x + t • (Pi.single i w : Gas n)) = packet B f x := by
  unfold packet
  refine Finset.prod_congr rfl ?_
  intro j hj
  have hji : j ≠ i := by
    rintro rfl
    exact hi hj
  simp [Pi.single_eq_of_ne hji]

private theorem packet_line_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} (hg : Differentiable ℝ g) (x v : E) :
    HasDerivAt (fun t : ℝ => g (x + t • v)) (fderiv ℝ g x v) 0 := by
  change HasLineDerivAt ℝ g (fderiv ℝ g x v) x v
  apply (hg x).hasFDerivAt.hasLineDerivAt

theorem packet_deriv {f : V → ℝ} (hf : ContDiff ℝ ∞ f)
    (A : Finset (Idx n)) (i : Idx n) (x : Gas n) (w : V) :
    fderiv ℝ (packet A f) x (Pi.single i w) =
      if i ∈ A then packet (A.erase i) f x * fderiv ℝ f (x i) w else 0 := by
  have hd : Differentiable ℝ f := hf.differentiable (by simp)
  have hline := packet_line_deriv (packet_differentiable hd A) x
    (Pi.single i w : Gas n)
  by_cases hi : i ∈ A
  · rw [if_pos hi]
    have hsplit (y : Gas n) :
        packet A f y = packet (A.erase i) f y * f (y i) := by
      exact (Finset.prod_erase_mul A (fun j => f (y j)) hi).symm
    have heq :
        (fun t : ℝ => packet A f (x + t • (Pi.single i w : Gas n))) =
          fun t : ℝ => packet (A.erase i) f x * f (x i + t • w) := by
      funext t
      rw [hsplit, packet_line_constant (f := f)
        (show i ∉ A.erase i by simp) x w t]
      simp
    rw [heq] at hline
    exact hline.unique ((packet_line_deriv hd (x i) w).const_mul
      (packet (A.erase i) f x))
  · rw [if_neg hi]
    have heq :
        (fun t : ℝ => packet A f (x + t • (Pi.single i w : Gas n))) =
          fun _ : ℝ => packet A f x := by
      funext t
      exact packet_line_constant hi x w t
    rw [heq] at hline
    exact hline.unique (hasDerivAt_const (0 : ℝ) (packet A f x))

end Cluster

end Landau
