-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelSumInt
public import Landau.PeelMaskBound
public import Landau.PeelMainBound
public import Landau.PeelObserved
public import Landau.PeelPartialCost

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Peel

open scoped ContDiff
variable {n : ℕ} {B K L γ : ℝ} {f : Gas n → ℝ} {v : Gas n} {A : Finset (Idx n)}

variable {k : ℕ} {r : Frame A k}
variable {ν : Measure (Data A)}
variable {u : Field n} {ψ : ℝ → ℝ} {p : Family n}


theorem sum_slow_point (hc : MarkCut L ψ) (hl : 48 ≤ L)
    (hg : γ ≤ 0) (hγ : -4 ≤ γ) (hu : ContDiff ℝ ∞ u)
    (x : Gas n) (hx : x ∈ shell n) :
    (∑ A, slowCharge u ψ A x) ≤
      162 * L ^ (|γ|/2) * fullCharge γ (rotation u) x +
        24 * Count n * (markTail L x * squareData u x) := by
  have hd (A : Finset (Idx n)) : slowCharge u ψ A x ≤
      2 * (maskWeight (fun s => ψ s ^ 2) A x *
        (81 * L^(|γ|/2) * fullCharge γ (rotation u) x)) +
      24 * Count n * u x ^ 2 * ∑ i ∈ Aᶜ, edgeTerm ψ A L x i :=
    (slow_charge_sum hc hu A x hx (slow_mask_bound hc hl A x)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (mask_main hc hl hg hγ u A x) (by norm_num)) le_rfl)
  refine (Finset.sum_le_sum (s := Finset.univ) fun A _ => hd A).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,mask_total hc,← Finset.mul_sum]
  unfold edgeTerm squareData
  rw [partial_cost hc hl x]
  ring

theorem slow_total (hc : MarkCut L ψ) (hl : 48 ≤ L)
    (hg : γ ≤ 0) (hγ : -4 ≤ γ) (hu : ContDiff ℝ ∞ u)
    (hd : Density (πN n) (squareData u)) :
    (∑ A, slowD u ψ A) ≤
      162 * L ^ (|γ|/2) * (Count n * markD γ (rotation u)) +
      24 * Count n * markT L (squareData u) :=
  sum_slow_int hc hu hd (sum_slow_point hc hl hg hγ hu)

end Peel

end Landau
