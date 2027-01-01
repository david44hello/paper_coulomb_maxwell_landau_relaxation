-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.OrthogonalAction

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- The particle pairing, summed over the three spatial rows instead. -/
private lemma pairing_rows {n : ℕ} (x y : Gas n) :
    (∑ i, inner ℝ (x i) (y i)) =
      ∑ k : Fin 3, inner ℝ (rowMatrix x k) (rowMatrix y k) := by
  have hx : ∀ i : Idx n, inner ℝ (x i) (y i) = ∑ k : Fin 3, inner ℝ (x i k) (y i k) :=
    fun i => PiLp.inner_apply (x i) (y i)
  have hk : ∀ k : Fin 3, inner ℝ (rowMatrix x k) (rowMatrix y k) =
      ∑ i : Idx n, inner ℝ (x i k) (y i k) :=
    fun k => PiLp.inner_apply (rowMatrix x k) (rowMatrix y k)
  calc (∑ i, inner ℝ (x i) (y i))
      = ∑ i : Idx n, ∑ k : Fin 3, inner ℝ (x i k) (y i k) :=
        Finset.sum_congr rfl fun i _ => hx i
    _ = ∑ k : Fin 3, ∑ i : Idx n, inner ℝ (x i k) (y i k) := Finset.sum_comm
    _ = ∑ k : Fin 3, inner ℝ (rowMatrix x k) (rowMatrix y k) :=
        Finset.sum_congr rfl fun k _ => (hk k).symm

/-- A norm preserving label operator preserves inner products (polarization). -/
private lemma label_inner {n : ℕ} {U : ParticleOp n} (h : labelOrthogonal U)
    (a b : Row n) : inner ℝ (U a) (U b) = inner ℝ a b := by
  have hn : ∀ z, ‖U z‖ = ‖z‖ := h.1
  have h1 := norm_add_sq_real (U a) (U b)
  have h2 := norm_add_sq_real a b
  rw [← map_add, hn (a + b), hn a, hn b] at h1
  linarith

/-- Coordinates of a sum of particle vectors. -/
private lemma gas_sum_coord {n : ℕ} (z : Gas n) (k : Fin 3) :
    (∑ i, z i) k = ∑ i, z i k := by
  first
    | exact map_sum (EuclideanSpace.proj k : V →L[ℝ] ℝ) z Finset.univ
    | simp

theorem act_pairing {n : ℕ} {U : ParticleOp n} (h : labelOrthogonal U)
    (x y : Gas n) : (∑ i, inner ℝ (act U x i) (act U y i)) = ∑ i, inner ℝ (x i) (y i) := by
  refine (pairing_rows (act U x) (act U y)).trans (Eq.trans ?_ (pairing_rows x y).symm)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [act_row, act_row, label_inner h]

theorem act_center_sum {n : ℕ} {U : ParticleOp n} (h : labelOrthogonal U)
    (x : Gas n) : (∑ i, act U x i) = ∑ i, x i := by
  ext k
  have hs : (∑ i, act U x i k) = ∑ i, x i k := h.2 (rowMatrix x k)
  exact (gas_sum_coord (act U x) k).trans (hs.trans (gas_sum_coord x k).symm)

end Landau
