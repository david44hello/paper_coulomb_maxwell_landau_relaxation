-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterTransfer
public import Landau.ClusterInnerTest
public import Landau.ClusterControlAll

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

theorem inner_singular_bound (hp : Polar r ν) (h : Regime R δ a) (hA : Group R A)
    (hf : Profile R δ a f) (i j : ↥A) (hij : i ≠ j) (ha : 0 < α) (ha' : α ≤ 1)
    (he : 0 < ε) {C : ℝ} (hC : 0 < C)
    (hball : ∀ z : V, (∫ v in Metric.ball z (5*δ), singular α ε v z) ≤ C*(5*δ)^(3-α)) :
    (∫ x, residue A f i.val x * onSlab R δ a (x i.val) *
      singular α ε (x i.val) (x j.val) ∂πN n) ≤
      exp 100 * C * 125 / a * δ^(-α) * normMass (packet A f) := by
  have ht := inner_test ha ha' he h hball i j hij
  have hd : 0 ≤ C * (5 * δ) ^ (3 - α) :=
    mul_nonneg hC.le (Real.rpow_nonneg (mul_nonneg (by norm_num) h.thin.le) _)
  have hb := integrate_residue hp h hA hf i hd ht
  have hm : 0 ≤ normMass (packet A f) := by
    unfold normMass
    exact integral_nonneg fun x => sq_nonneg (packet A f x)
  have hs := mul_le_mul_of_nonneg_right (cost_scale ha ha' h hC) hm
  refine le_trans (le_of_eq ?_) (hb.trans hs)
  apply integral_congr_ae
  filter_upwards with x
  change residue A f i.val x * onSlab R δ a (x i.val) *
      singular α ε (x i.val) (x j.val) =
    residue A f i.val x * (onSlab R δ a (x j.val) *
      (onSlab R δ a (x i.val) * singular α ε (x i.val) (x j.val)))
  by_cases hz : residue A f i.val x = 0
  · simp only [hz, zero_mul]
  · have hpkt : packet (A.erase i.val) f x ≠ 0 := by
      intro hzero
      apply hz
      simp [residue, hzero]
    have hj : j.val ∈ A.erase i.val :=
      Finset.mem_erase.mpr ⟨fun e => hij (Subtype.ext e.symm), j.property⟩
    have hmem : x j.val ∈ slab R δ a :=
      (packet_bound hf (A.erase i.val) x).2 hpkt j.val hj
    have hone : onSlab R δ a (x j.val) = 1 := by
      unfold onSlab
      rw [Set.indicator_of_mem hmem]
    rw [hone, one_mul, mul_assoc]

end Cluster

end Landau
