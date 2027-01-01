-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SharpEventCount
public import Landau.BlockTest
public import Landau.ClusterMixIntegral

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sharp

variable {n : ℕ} {γ L N R T : ℝ} {F u : Field n} {ψ : ℝ → ℝ}
open Cluster

theorem mixture_mass (hs : ContDiff ℝ ∞ u) (hz : normMass u = 1)
    (hsupp : ∀ x ∉ hit n, u x = 0) :
    1/2 ≤ testMass (mix u (1/2)) (hit n) := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  obtain ⟨hm, _, hsym⟩ := hit_bound n
  let g : Field n := (hit n).indicator (fun _ => (1 : ℝ))
  have hg : Measurable g := measurable_const.indicator hm
  have hi : Integrable g (πN n) :=
    (integrable_const (μ := πN n) (1 : ℝ)).indicator hm
  have hperm : ∀ (e : Equiv.Perm (Idx n)) (x : Gas n), g (x ∘ e) = g x := by
    intro e x
    by_cases hx : x ∈ hit n
    · have he : x ∘ e ∈ hit n := (hsym e x).mpr hx
      simp [g, hx, he]
    · have he : x ∘ e ∉ hit n := fun h => hx ((hsym e x).mp h)
      simp [g, hx, he]
  have htest : shellTest u g = 1 := by
    rw [← hz]
    unfold shellTest normMass
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ hit n
    · simp [g, hx]
    · simp [hsupp x hx]
  have hnonneg : 0 ≤ ∫ x, g x ∂πN n := by
    apply integral_nonneg
    intro x
    by_cases hx : x ∈ hit n <;> simp [g, hx]
  have hmass : testMass (mix u (1/2)) (hit n) =
      ∫ x, mix u (1/2) x * g x ∂πN n := by
    unfold testMass
    rw [← integral_indicator hm]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ hit n <;> simp [g, hx]
  rw [hmass, mix_integral hs (1/2) hg hi hperm, htest]
  linarith only [hnonneg]

end Sharp

end Landau
