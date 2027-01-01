-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftGraph
public import Landau.SoftByParts
public import Landau.SoftSetup
public import Landau.SoftClock
public import Landau.SoftDifferential
public import Landau.SoftContinuity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

variable {G : ℝ → ℝ → ℝ}

theorem path_estimate (theory : MarkovTheory) (sem : SemigroupResult γ)
    (hg : γ ≤ 0) (step : stepLaw γ k G) : pathEstimate γ k G := by
  intro n hn S hs φ hφ u hd hh hu T hT
  haveI := gas_probability n
  have hn' : 1 ≤ n := by omega
  have he : evolves γ (fun s => S s u) := by
    refine ⟨S,hs,fun t _ => ?_⟩
    exact congrArg (S t) (hs.start u).symm
  have hd0 : Density (πN n) (S 0 u) := by rw [hs.start]; exact hd
  have hh0 : FiniteH (πN n) (S 0 u) := by rw [hs.start]; exact hh
  have hbal := sem.1.entropyLaw hn' _ he hd0 hh0
  have hden := sem.1.density hn' _ he hd0 hh0
  have hH := hbal.nonneg 0 le_rfl
  obtain ⟨σ,Λ,A,b,hA,hb,hp,hbound⟩ := step T hT _ hH
  have hdb := graph_to_density hg hb (graph_from_pair hb hp)
  have hr := (sem.2 n hn').2.2 S hs
  have hgen := (hr φ hφ.1).1
  have hbase : 0 ≤ pairing (S 0 u) (radial φ) := by
    apply integral_nonneg_of_ae
    filter_upwards [hd0.nonneg] with x hx
    exact mul_nonneg hx ((level_radial hφ x) ▸ level_nonneg k x)
  have hmax := soft_clock hT hbal
    (pairing_continuous theory hs hu hgen.1)
    (pairing_continuous theory hs hu hgen.2.1)
    (fun _ h => pairing_differentiable theory hs hu hgen h)
    hA (by positivity : 0 ≤ (2*T)⁻¹) hb (factor_half hT) (by
      intro s h d hd1 hd2
      exact density_to_flow hdb hn hr hφ (hden s h).1
        (hs.contraction 2 (by norm_num) s h u hu).1 ⟨hd1,hd2⟩) hbase
  have he' := hmax.trans (add_le_add le_rfl hbound)
  rw [hs.start] at he'
  exact he'

end Soft

end Landau
