-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Isotropy
public import Landau.FlatMeasure

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Isotropic
variable {n : ℕ}

private def constFlat (n : ℕ) (v : V) : Flat n :=
  WithLp.toLp 2 (fun _ : Idx n => v)

private lemma fix_const {U : Op n} (hu : Orth U) (v : V) :
    U (constFlat n v) = constFlat n v := by
  let z := constFlat n v
  change U z = z
  have h : inner ℝ (U z) z = inner ℝ z z := by
    change (∑ i, inner ℝ (U z i) v) = ∑ i, inner ℝ (z i) v
    rw [← sum_inner, ← sum_inner, hu.2 z]
  have h' : inner ℝ z (U z) = inner ℝ z z := by
    rw [real_inner_comm, h]
  have hn : inner ℝ (U z) (U z) = inner ℝ z z := by
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu.1 z]
  have hd : inner ℝ (U z - z) (U z - z) = 0 := by
    simp only [inner_sub_left, inner_sub_right, hn, h, h', sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hd)

private lemma flat_energy (z : Flat n) :
    energy (WithLp.ofLp z) = ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  change (∑ i, ‖z i‖ ^ 2) = ∑ i, inner ℝ (z i) (z i)
  simp only [real_inner_self_eq_norm_sq]

private lemma move_energy {U : Op n} (hu : Orth U) (x : Gas n) :
    energy (move U x) = energy x := by
  let z : Flat n := WithLp.toLp 2 x
  calc
    energy (move U x) = ‖U z‖ ^ 2 := flat_energy (U z)
    _ = ‖z‖ ^ 2 := by rw [hu.1 z]
    _ = energy x := (flat_energy z).symm

private lemma move_center {U : Op n} (hu : Orth U) (x : Gas n) :
    move U (center x) = center (move U x) := by
  let z : Flat n := WithLp.toLp 2 x
  change WithLp.ofLp (U (z - constFlat n ((Count n)⁻¹ • ∑ i, z i))) =
    WithLp.ofLp (U z - constFlat n ((Count n)⁻¹ • ∑ i, U z i))
  rw [map_sub, fix_const hu, hu.2 z]

theorem respects_affine {U : Op n} (hu : Orth U) (u : V) (T : ℝ) (x : Gas n) :
    move U (affine u T x) = affine u T (move U x) ∧
    move U (gasRadial x) = gasRadial (move U x) := by
  constructor
  · let z : Flat n := WithLp.toLp 2 x
    change WithLp.ofLp (U (constFlat n u + √T • z)) =
      WithLp.ofLp (constFlat n u + √T • U z)
    rw [map_add, map_smul, fix_const hu]
  · unfold gasRadial
    rw [← move_center hu x, move_energy hu]
    let a : ℝ := √(3 * Count n) / √(energy (center x))
    let w : Flat n := WithLp.toLp 2 (center x)
    change WithLp.ofLp (U (a • w)) = WithLp.ofLp (a • U w)
    rw [map_smul]

end Isotropic

end Landau
