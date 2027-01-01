-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.ClusterDefs
public import Landau.SoftFluxBridge
public import Landau.DualPair

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Cluster

variable {n m : ℕ} {R δ a α k ε Z : ℝ} {A : Finset (Idx n)} {u : Field n}

theorem zero_drift {γ : ℝ} (S : Flow n) (hs : Canonical γ S)
    (hl : radialLimit γ S) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    (∫ x, drift γ 0 φ x ∂πN n) = 0 := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  change Generated (form γ) S at hs
  obtain ⟨hv, hg, hlim⟩ := (hl φ hφ).1
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hone : MemLp (fun _ : Gas n => (1 : ℝ)) 2 (πN n) :=
    memLp_const 1
  have hS : ∀ t : ℝ, 0 < t → MemLp (S t (radial φ)) 2 (πN n) := by
    intro t ht
    exact (hs.contraction 2 h12 t ht.le _ hv).1
  let q : ℝ → Field n := fun t => t⁻¹ • (S t (radial φ) - radial φ)
  have hq : ∀ t : ℝ, 0 < t → MemLp (q t) 2 (πN n) := by
    intro t ht
    exact ((hS t ht).sub hv).const_smul (t⁻¹)
  have hpair := Soft.test_pairing_limit hone hg q hq hlim
  have hz : Tendsto (fun t => pairing (fun _ => 1) (q t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    simp only [pairing, q, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, one_mul]
    rw [integral_const_mul,
      integral_sub ((hS t ht').integrable h12) (hv.integrable h12),
      pairing_mass hs hv ht'.le, sub_self, mul_zero]
  simpa only [pairing, one_mul] using tendsto_nhds_unique hpair hz

end Cluster

end Landau
