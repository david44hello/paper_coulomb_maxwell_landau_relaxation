-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.BlockDiss

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem joint_borel {n : ℕ} {f : V → ℝ} {g : V → V} (γ L : ℝ) (hf : Measurable f)
    (hd : Measurable (costDensity (n := n) γ f g)) :
    Measurable (jointD n γ f g) ∧ Measurable (jointT n L f) ∧ Measurable (total n f) := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  have ha : Measurable (fun p : Parameters × Gas n => affineTest p.1 p.2) := by
    apply Continuous.measurable
    unfold affineTest affine
    apply continuous_pi
    intro i
    fun_prop
  have hv (i : Idx n) :
      Measurable (fun p : Parameters × Gas n => affineTest p.1 p.2 i) :=
    (measurable_pi_apply i).comp ha
  have hp : Measurable (fun p : Parameters × Gas n => profile f p.1 p.2) := by
    unfold profile raw
    apply Finset.measurable_prod
    intro i _
    exact hf.comp (hv i)
  have ht : Measurable (energyTail L) := by
    have hsq : Measurable (fun v : V => ‖v‖ ^ 2) := by fun_prop
    unfold energyTail
    exact Measurable.ite (measurableSet_lt measurable_const hsq) hsq measurable_const
  refine ⟨?_, ?_, ?_⟩
  · unfold jointD
    apply Measurable.lintegral_prod_right
    exact hd.comp ha
  · unfold jointT
    apply Measurable.lintegral_prod_right
    exact ((ht.comp (hv 0)).mul hp).ennreal_ofReal
  · unfold total
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    exact hp.stronglyMeasurable

end Landau
