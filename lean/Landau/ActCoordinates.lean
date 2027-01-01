-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.OrthogonalAction

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Pairing with the all-ones row gives the sum of the entries. -/
private theorem inner_ones_row {n : ℕ} {b : Row n} (hb : ∀ i, b i = 1) (z : Row n) :
    inner ℝ z b = ∑ i, z i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hb i]
  simp

/-- A label-orthogonal operator fixes the all-ones row. -/
private theorem ones_row_fixed {n : ℕ} {U : ParticleOp n} (h : labelOrthogonal U)
    {b : Row n} (hb : ∀ i, b i = 1) : U b = b := by
  obtain ⟨hnorm, hsum⟩ := h
  have h0 : ‖U b - b‖ ^ 2 = 0 := by
    have h1 : inner ℝ (U b) b = ‖b‖ ^ 2 := by
      rw [inner_ones_row hb (U b), hsum b, ← inner_ones_row hb b,
        real_inner_self_eq_norm_sq]
    rw [norm_sub_sq_real, hnorm b, h1]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0))

theorem act_axis {n : ℕ} (U : ParticleOp n) (z : V) (b : Row n) :
    act U (fun i => b i • z) = fun i => (U b) i • z := by
  funext i
  ext k
  have h : (WithLp.toLp 2 (fun j => (b j • z) k) : Row n) = z k • b := by
    ext j
    simp [mul_comm]
  change U (WithLp.toLp 2 (fun j => (b j • z) k)) i = ((U b) i • z) k
  rw [h, map_smul]
  simp [mul_comm]

theorem act_constant {n : ℕ} {U : ParticleOp n} (h : labelOrthogonal U) (z : V) :
    act U (fun _ => z) = fun _ => z := by
  obtain ⟨b, hb⟩ : ∃ b : Row n, ∀ i, b i = 1 :=
    ⟨WithLp.toLp 2 (fun _ => 1), fun _ => rfl⟩
  have hz : (fun _ : Idx n => z) = fun i => b i • z := by
    funext i
    rw [hb i, one_smul]
  rw [hz, act_axis, ones_row_fixed h hb]

end Landau
