-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockTest

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem radial_affine {n : ℕ} {z : Parameters} (hz : 0 < z.2)
    {x : Gas n} (hx : x ∈ shell n) : gasRadial (affineTest z x) = x := by
  change gasRadial (affine z.1 z.2 x) = x
  obtain ⟨hs, he⟩ := affine_shell z.1 hz hx
  have hn : 0 < Count n := by
    unfold Count
    positivity
  have h3 : 0 < 3 * Count n := by positivity
  have hc : center (affine z.1 z.2 x) =
      fun i => affine z.1 z.2 x i - z.1 := by
    funext i
    unfold center
    rw [hs, smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
  have henergy : energy (center (affine z.1 z.2 x)) =
      3 * Count n * z.2 := by
    rw [hc]
    exact he
  have hscale : √(3 * Count n) / √(3 * Count n * z.2) = (√z.2)⁻¹ := by
    rw [Real.sqrt_mul h3.le, ← div_div,
      div_self (Real.sqrt_pos.2 h3).ne', one_div]
  unfold gasRadial
  rw [henergy, hc, hscale]
  exact affine_inverse z.1 hz x

end Landau
