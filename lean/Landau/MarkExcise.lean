-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkSmooth
public import Landau.MarkSupport

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem sector_empty {n : ℕ} {L : ℝ} {ψ : ℝ → ℝ} (hc : MarkCut L ψ)
    (hl : 48 ≤ L) (J : Finset (Idx n)) (hj : Count n / 32 < J.card)
    (F : Field n) : H (πN n) (sector F (fun s => ψ s ^ 2) J) = 0 := by
  have hz : ∀ᵐ x ∂πN n, sector F (fun s => ψ s ^ 2) J x = 0 := by
    filter_upwards [gas_shell n] with x hx
    by_cases ha : x ∈ admissible J
    · have hmask : maskWeight (fun s => ψ s ^ 2) J x = 0 := by
        by_contra hp
        have hgood : (∑ i ∈ J, ‖x i‖ ^ 2) ≤ 3 * Count n / 2 := by
          change (∑ i ∈ J, ‖x i‖ ^ 2) ≤ 3 / 2 * Count n at ha
          calc
            _ ≤ 3 / 2 * Count n := ha
            _ = 3 * Count n / 2 := by ring
        have hmarked := (mark_support hc x J hp).1
        exact (not_le_of_gt hj) (marker_count x hx hl J hmarked hgood).1
      simp [sector, Set.indicator, ha, hmask]
    · simp [sector, Set.indicator, ha]
  unfold H
  calc
    _ = ∫ _x : Gas n, (0 : ℝ) ∂πN n := by
      apply integral_congr_ae
      filter_upwards [hz] with x hx
      simp [hx]
    _ = 0 := by simp

end Landau
