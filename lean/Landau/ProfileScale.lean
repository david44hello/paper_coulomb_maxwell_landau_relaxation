-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.HalfGlued
public import Landau.HalfTaylor
public import Landau.HalfSmooth
public import Landau.HalfData
public import Landau.HalfContinuous
public import Landau.FlowSigned
public import Landau.UnitGrad
public import Landau.UnitVector
public import Landau.UnitScale
public import Landau.UnitPower
public import Landau.SevenInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace UnitSphere

theorem estimate (hs : Sobolev) : SevenSobolev := by
  intro F hf R hR hd
  let g := fun x => √(F x)
  have hsm : ContDiff ℝ ∞ g := hf.1.sqrt fun x => (hf.2.1 x).ne'
  have hl : ContDiff ℝ ∞ (lift g) := hsm.comp (contDiff_id.const_smul (√(21:ℝ)))
  have hproj (x : Gas 5) : projected ((√(21:ℝ))⁻¹ • x) (grad (lift g) ((√(21:ℝ))⁻¹ • x)) =
      √(21:ℝ) • sphereGrad g x := by
    rw [gradient hsm,smul_inv_smul₀ (by positivity : √(21:ℝ) ≠ 0), projected_scale]
    rfl
  have henergy : cost (lift g) ≤ ENNReal.ofReal (21*R) := by
    rw [project_cost hproj hl,ENNReal.ofReal_mul (by norm_num)]
    exact mul_le_mul' le_rfl hd
  have hmass : (∫ x, lift g x ^ 2 ∂prob) = 1 := by
    simpa only [Real.rpow_one,hf.2.2.mass] using (integral_power hf 1)
  have hi := hs (lift g) hl (21*R) (by positivity) henergy
  rw [hmass,show 4/(17*15)*(21*R) = 4*21/(17*15)*R by ring] at hi
  exact (integral_power hf ((17:ℝ)/15)).symm.trans_le hi

end UnitSphere

namespace HalfProfile

theorem extension {φ : ℝ → ℝ} (hf : ContDiffOn ℝ 2 φ (Ici 0)) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ ∧ EqOn ψ φ (Ici 0) ∧
      EqOn (deriv ψ) (derivWithin φ (Ici 0)) (Ici 0) ∧
      EqOn (deriv (deriv ψ)) (derivWithin (derivWithin φ (Ici 0)) (Ici 0)) (Ici 0) := by
  obtain ⟨u,v,hu,hv,hc⟩ := derivatives hf
  obtain ⟨h₁,h₂⟩ := taylor (φ 0) (u 0) (v 0)
  have hd := glue hu h₁ (by simp) (by simp)
  have he := glue hv h₂ (by simp) rfl
  refine ⟨_,smooth hd he (joined_cont hc),?_,?_,?_⟩
  · exact fun x hx => ite_eq_left (show 0 ≤ x from hx)
  · intro x hx
    rw [(hd x).deriv,ite_eq_left (show 0 ≤ x from hx), (hu x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)]
  · intro x hx
    have ha : derivWithin φ (Ici 0) =ᶠ[𝓝[Ici 0] x] u := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hu y hy).derivWithin (uniqueDiffOn_Ici 0 y hy)
    rw [funext (fun y => (hd y).deriv),(he x).deriv,ite_eq_left (show 0 ≤ x from hx),
      ha.derivWithin_eq ((hu x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)),
      (hv x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)]

end HalfProfile

end Landau
