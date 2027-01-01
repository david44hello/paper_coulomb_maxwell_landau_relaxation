-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.PeelTerms
public import Landau.MarkSupport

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

theorem avg_support (hc : MarkCut L ψ) (hL : 48 ≤ L) (a : Data A)
    (ha : 0 < avg r (bulk u ψ A) a) :
    48 * (A.card : ℝ) ≤ observed a ∧ observed a ≤ 3/2 * Count n := by
  have hex : ∃ y : Gas k, bulk u ψ A (fill r a y) ≠ 0 := by
    by_contra! hz
    apply (ne_of_gt ha)
    simp [avg, hz]
  obtain ⟨y, hy⟩ := hex
  unfold bulk sector at hy
  have hx : fill r a y ∈ admissible A := by
    by_contra hn
    simp [Set.indicator, hn] at hy
  rw [Set.indicator_of_mem hx] at hy
  have hw : maskWeight (fun s => ψ s ^ 2) A (fill r a y) ≠ 0 := by
    intro hz
    apply hy
    simp only [hz, mul_zero]
  have hs := (mark_support hc (fill r a y) A hw).1
  change markEnergy A (fill r a y) ≤ 3/2 * Count n at hx
  rw [← r.load_fill a y]
  refine ⟨?_, hx⟩
  calc
    48 * (A.card : ℝ) = ∑ _i ∈ A, (48 : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ markEnergy A (fill r a y) := by
      unfold markEnergy
      exact Finset.sum_le_sum fun i hi => le_trans hL (hs i hi).le

end Peel

end Landau
