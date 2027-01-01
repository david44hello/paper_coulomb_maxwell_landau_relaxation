-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private lemma flux_cross_smul (v w : V) (c : ℝ) :
    cross v (c • w) = c • cross v w := by
  change WithLp.toLp 2 (v.ofLp ⨯₃ (c • w.ofLp)) =
    WithLp.toLp 2 (c • (v.ofLp ⨯₃ w.ofLp))
  rw [map_smul]

theorem flux_factor {n : ℕ} (f : V → ℝ) (g : V → V) {i j : Idx n} (h : i ≠ j)
    (x : Gas n) :
    transportFlux f g i j x =
      (∏ k ∈ (Finset.univ.erase i).erase j, √(f (x k))) •
        cross (x i-x j) (√(f (x j)) • g (x i) - √(f (x i)) • g (x j)) := by
  have hj : j ∈ Finset.univ.erase i :=
    Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ j⟩
  have hi : i ∈ Finset.univ.erase j :=
    Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩
  have he : (Finset.univ.erase j).erase i =
      (Finset.univ.erase i).erase j := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact and_comm
  unfold transportFlux gradProduct
  rw [← Finset.prod_erase_mul _ (fun k => √(f (x k))) hj,
      ← Finset.prod_erase_mul _ (fun k => √(f (x k))) hi,
      he, mul_smul, mul_smul, ← smul_sub, flux_cross_smul]

end Landau
