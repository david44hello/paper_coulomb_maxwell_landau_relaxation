-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem integrate_charge {ν : Measure Parameters} {W : Set Parameters} {P D T M : Parameters → ℝ≥0∞}
    {r a c u : ℝ≥0∞} (hr : r ≠ ⊤) (ha : a ≠ ⊤) (hc : c ≠ ⊤) (hu : u ≠ ⊤)
    (hd : Measurable D) (ht : Measurable T) (hm : Measurable M)
    (hp : ∀ᵐ z ∂ν.restrict W, r * P z ≤ (a*4)*D z + (c*4)*T z + u*M z)
    (h1 : (∫⁻ z, M z ∂ν) = 1) :
    r * (∫⁻ z in W, P z ∂ν) ≤ (a*4)*(∫⁻ z, D z ∂ν) + (c*4)*(∫⁻ z, T z ∂ν) + u := by
  have hD : Measurable (fun z => (a * 4) * D z) :=
    measurable_const.mul hd
  have hT : Measurable (fun z => (c * 4) * T z) :=
    measurable_const.mul ht
  have hDT : Measurable (fun z => (a * 4) * D z + (c * 4) * T z) :=
    hD.add hT
  calc
    r * (∫⁻ z in W, P z ∂ν) = ∫⁻ z in W, r * P z ∂ν := by
      symm
      apply lintegral_const_mul' <;> exact hr
    _ ≤ ∫⁻ z in W, (a*4)*D z + (c*4)*T z + u*M z ∂ν :=
      lintegral_mono_ae hp
    _ ≤ ∫⁻ z, (a*4)*D z + (c*4)*T z + u*M z ∂ν := by
      apply setLIntegral_le_lintegral
    _ = (a*4)*(∫⁻ z, D z ∂ν) + (c*4)*(∫⁻ z, T z ∂ν) + u := by
      rw [lintegral_add_left hDT, lintegral_add_left hD,
        lintegral_const_mul _ hd, lintegral_const_mul _ ht,
        lintegral_const_mul _ hm, h1, mul_one]

end Landau
