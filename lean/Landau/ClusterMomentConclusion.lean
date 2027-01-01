-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterMeanCandidate
public import Landau.ClusterBulkTests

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

theorem candidate_power (proj : ProjectionLaw) (hk : 5 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ} {A : Finset (Idx n)} {r : Frame A m}
    {ν : Measure (Data A)} {R δ a p : ℝ} {f : V → ℝ},
    Polar r ν → Regime R δ a → Group R A → Profile R δ a f →
    0 < p → p < 1 → p * R^(2*k-2) = 1 → 0 < normMass (packet A f) →
    Good (candidate A f p) →
    moment (πN n) (candidate A f p) k ≤ C := by
  obtain ⟨C₁, hC₁, hu⟩ := uniform_power proj hk
  obtain ⟨C₂, hC₂, ho⟩ := outside_power proj hk
  refine ⟨2 * (C₁ + C₂) + (2 : ℝ)^(2*k), by positivity, ?_⟩
  intro n m A r ν R δ a p f hpol h hA hf hp hp' he hZ hg
  have hcount : (6 : ℝ) ≤ Count n := by
    nlinarith only [hA.large, h.large, sq_nonneg (R - 100)]
  have hn' : 6 ≤ n + 2 := by
    unfold Count at hcount
    exact_mod_cast hcount
  have hn : 4 ≤ n := by omega
  refine mean_candidate_bound h hA hf hk (add_pos hC₁ hC₂) hp hp' he hZ hg ?_ ?_
  · intro i
    exact (hu n hn i).trans (le_add_of_nonneg_right hC₂.le)
  · intro i hi
    exact (ho hpol h hA hf i hi).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) hZ.le)

end Cluster

end Landau
