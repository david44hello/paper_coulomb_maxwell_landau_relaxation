-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem lifted_eq {n : ℕ} (f : V → ℝ) (g : V → V) (z : Parameters)
    (h : ∀ (x p : Gas n) (T : ℝ) (i j : Idx n) (k : Fin 3),
      (∑ m, inner ℝ (p m) (√T • pairDirection i j k x m)) =
        cross (√T • (x i-x j)) (p i-p j) k) :
    (fun i j x => WithLp.toLp 2 (fun k =>
      (√(total n f z))⁻¹ * (∑ m, inner ℝ (gradProduct f g (affineTest z x) m)
        (√z.2 • pairDirection i j k x m)))) = lifted (n := n) f g z := by
  funext i j x
  have hd : affineTest z x i - affineTest z x j = √z.2 • (x i - x j) := by
    change (z.1 + √z.2 • x i) - (z.1 + √z.2 • x j) = _
    rw [add_sub_add_left_eq_sub, smul_sub]
  ext k
  change (√(total n f z))⁻¹ *
      (∑ m, inner ℝ (gradProduct f g (affineTest z x) m)
        (√z.2 • pairDirection i j k x m)) =
    (√(total n f z))⁻¹ *
      cross (affineTest z x i - affineTest z x j)
        (gradProduct f g (affineTest z x) i - gradProduct f g (affineTest z x) j) k
  rw [h x (gradProduct f g (affineTest z x)) z.2 i j k, hd]

end Landau
