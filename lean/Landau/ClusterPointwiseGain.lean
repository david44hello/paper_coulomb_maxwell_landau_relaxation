-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterProjection
public import Landau.ClusterPacket

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}
open Peel
variable {f : V → ℝ} {r : Frame A m} {ν : Measure (Data A)}

theorem weighted_gain (h : Regime R δ a) (hf : Profile R δ a f)
    (i j : ↥A) (he : 0 < ε) (α k : ℝ) {c D d : ℝ} (hd : 0 ≤ D)
    (hb : ∀ v ∈ slab R δ a, ∀ w ∈ slab R δ a,
      c - D * (Metric.ball w d).indicator (fun z => singular α ε z w) v ≤
        changeQ α ε k v w) (x : Gas n) :
    c * packet A f x ^ 2 -
      D * (residue A f i.val x * closeKernel α ε R δ a d i j (readout A x)) ≤
    packet A f x ^ 2 * changeQ α ε k (x i.val) (x j.val) := by
  have hr : 0 ≤ residue A f i.val x := by
    unfold residue
    exact sq_nonneg _
  have hK : 0 ≤ closeKernel α ε R δ a d i j (readout A x) := by
    by_cases hball : x i.val ∈ Metric.ball (x j.val) d
    · simp only [closeKernel, readout, Set.indicator_of_mem hball]
      apply mul_nonneg
      · by_cases hs : x i.val ∈ slab R δ a
        · rw [onSlab, Set.indicator_of_mem hs]
          exact zero_le_one
        · rw [onSlab, Set.indicator_of_notMem hs]
      · unfold singular
        exact Real.rpow_nonneg (add_nonneg (sq_nonneg _) he.le) _
    · simp only [closeKernel, readout, Set.indicator_of_notMem hball, le_refl]
  by_cases hp : packet A f x = 0
  · rw [hp, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg hd (mul_nonneg hr hK))
  · have hi : x i.val ∈ slab R δ a :=
      (packet_bound hf A x).2 hp i.val i.property
    have hj : x j.val ∈ slab R δ a :=
      (packet_bound hf A x).2 hp j.val j.property
    have hclose :
        closeKernel α ε R δ a d i j (readout A x) =
          (Metric.ball (x j.val) d).indicator
            (fun z => singular α ε z (x j.val)) (x i.val) := by
      by_cases hball : x i.val ∈ Metric.ball (x j.val) d
      · simp only [closeKernel, readout, Set.indicator_of_mem hball,
          onSlab, Set.indicator_of_mem hi, one_mul]
      · simp only [closeKernel, readout, Set.indicator_of_notMem hball]
    have hbound := hb (x i.val) hi (x j.val) hj
    rw [← hclose] at hbound
    have hpacket :
        packet A f x = f (x i.val) * packet (A.erase i.val) f x := by
      unfold packet
      exact (Finset.mul_prod_erase A (fun l => f (x l)) i.property).symm
    have hfactor : f (x i.val) ^ 2 ≤ 1 := by
      have hf' := hf.range (x i.val)
      rw [sq]
      calc
        f (x i.val) * f (x i.val) ≤ 1 * f (x i.val) :=
          mul_le_mul_of_nonneg_right hf'.2 hf'.1
        _ ≤ 1 := by rw [one_mul]; exact hf'.2
    have hsq : packet A f x ^ 2 ≤ residue A f i.val x := by
      rw [hpacket, mul_pow]
      change f (x i.val) ^ 2 * residue A f i.val x ≤ residue A f i.val x
      exact mul_le_of_le_one_left hr hfactor
    calc
      _ ≤ c * packet A f x ^ 2 -
          D * (packet A f x ^ 2 * closeKernel α ε R δ a d i j (readout A x)) := by
        exact sub_le_sub (le_refl _)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq hK) hd)
      _ = packet A f x ^ 2 *
          (c - D * closeKernel α ε R δ a d i j (readout A x)) := by
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound (sq_nonneg _)

end Cluster

end Landau
