-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarginalPair
public import Landau.FluxFactor
public import Landau.FluxTensor
public import Landau.FluxSum
public import Landau.FluxMeasPair
public import Landau.FluxBound
public import Landau.FluxBorel

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ} {f : V → ℝ} {g : V → V}

def binaryCost (γ : ℝ) (f : V → ℝ) (g : V → V) (z : V × V) :=
  pairWeight γ (z.1-z.2) * ENNReal.ofReal
    (‖cross (z.1-z.2) (√(f z.2) • g z.1 - √(f z.1) • g z.2)‖^2)

theorem one_pair_cost {i j : Idx n} (hij : i ≠ j)
    (γ : ℝ) (hf : Normalized f) (hg : Measurable g) :
    (∫⁻ x, pairWeight γ (x i-x j) * ENNReal.ofReal (‖transportFlux f g i j x‖^2)
      ∂flatVol n) = ∫⁻ z, binaryCost γ f g z ∂(volume.prod volume) := by
  have hmass : (∫⁻ v, ENNReal.ofReal (f v)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (density_integrable hf.density)
      hf.density.nonneg,hf.density.mass,ENNReal.ofReal_one]
  rw [← pair_integral i j hij _ hf.density.meas.ennreal_ofReal hmass
    (binaryCost γ f g) (pair_integrand_meas γ hf.density.meas hg)]
  exact lintegral_congr_ae (flux_tensor hf g γ i j hij (flux_factor f g hij))

theorem all_pair_cost (n : ℕ) (γ : ℝ) (hf : Normalized f) (hg : Measurable g) :
    (∫⁻ x, costDensity γ f g x ∂flatVol n) = nlCost γ f g := by
  let A := fun (i j : Idx n) (x : Gas n) => pairWeight γ (x i-x j) *
    ENNReal.ofReal (‖transportFlux f g i j x‖^2)
  have hm (i j : Idx n) : Measurable (A i j) := by
    have ht := transport_borel hf.density.meas hg i j
    unfold A pairWeight
    fun_prop
  have h0 (i : Idx n) (x : Gas n) : A i i x = 0 := by
    have hz : cross 0 (0 : V) = 0 := by unfold cross; rw [cross_self]; rfl
    simp [A,transportFlux,hz]
  exact flux_sum hm h0 (fun i j hij => one_pair_cost hij γ hf hg)

theorem joint_cost {ν : Measure Parameters} (hp : PolarProduct n ν)
    (γ : ℝ) (hf : Normalized f) (hg : Measurable g) :
    (∫⁻ z, jointD n γ f g z ∂ν) = nlCost γ f g := by
  haveI := gas_probability n
  haveI := hp.1
  have h := hp.2.2
  have hm := cost_borel (n := n) γ hf.density.meas hg
  rw [← all_pair_cost n γ hf hg]
  change _ = ∫⁻ x, costDensity γ f g x ∂Measure.pi (fun _ : Idx n => (volume : Measure V))
  rw [← h.map_eq,lintegral_map hm h.measurable]
  symm
  apply lintegral_prod
  exact (hm.comp h.measurable).aemeasurable

end Landau
