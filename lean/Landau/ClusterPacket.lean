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

theorem packet_smooth {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (A : Finset (Idx n)) :
    ContDiff ℝ ∞ (packet A f) := by
  induction A using Finset.induction_on with
  | empty =>
      have heq : packet (∅ : Finset (Idx n)) f =
          (fun _ : Gas n => (1 : ℝ)) := by
        funext x
        simp only [packet, Finset.prod_empty]
      rw [heq]
      exact contDiff_const
  | @insert i s hi ih =>
      have hproj : ContDiff ℝ ∞ (fun x : Gas n => x i) :=
        (ContinuousLinearMap.proj i : Gas n →L[ℝ] V).contDiff
      have heq : packet (insert i s) f =
          (fun x : Gas n => f (x i) * packet s f x) := by
        funext x
        simp only [packet, Finset.prod_insert hi]
      rw [heq]
      exact (hf.comp hproj).mul ih

theorem packet_bound {f : V → ℝ} (hf : Profile R δ a f) (A : Finset (Idx n)) (x : Gas n) :
    packet A f x ∈ Icc (0:ℝ) 1 ∧ (packet A f x ≠ 0 → ∀ i ∈ A, x i ∈ slab R δ a) := by
  unfold packet
  constructor
  · induction A using Finset.induction_on with
    | empty =>
        simp
    | @insert i s hi ih =>
        rw [Finset.prod_insert hi]
        constructor
        · exact mul_nonneg (hf.range (x i)).1 ih.1
        · calc
            f (x i) * (∏ j ∈ s, f (x j)) ≤ 1 * (∏ j ∈ s, f (x j)) :=
              mul_le_mul_of_nonneg_right (hf.range (x i)).2 ih.1
            _ = ∏ j ∈ s, f (x j) := one_mul _
            _ ≤ 1 := ih.2
  · intro h i hi
    by_contra hout
    apply h
    exact Finset.prod_eq_zero hi (hf.outside (x i) hout)

end Cluster

end Landau
