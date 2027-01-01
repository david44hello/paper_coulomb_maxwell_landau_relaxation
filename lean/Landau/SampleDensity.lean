-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SampleDefs
public import Landau.WindowMean

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Sample

open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : ℕ → Ω → V} {f a b : V → ℝ} {δ r t : ℝ} {n : ℕ}

private lemma law_moment {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (hf : Normalized f) (g u : V → E)
    (he : ∀ v, f v • g v = u v) (hu : Integrable u) :
    Integrable g (lawV f) ∧ (∫ v, g v ∂lawV f) = ∫ v, u v := by
  have hm : Measurable (fun v => ENNReal.ofReal (f v)) :=
    hf.density.meas.ennreal_ofReal
  have hfin : ∀ᵐ v ∂(volume : Measure V), ENNReal.ofReal (f v) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have heq : (fun v => (ENNReal.ofReal (f v)).toReal • g v) =ᵐ[volume] u := by
    filter_upwards [hf.density.nonneg] with v hv
    change (ENNReal.ofReal (f v)).toReal • g v = u v
    rw [ENNReal.toReal_ofReal hv, he v]
  unfold lawV
  constructor
  · rw [integrable_withDensity_iff_integrable_smul']
    · exact hu.congr heq.symm
    all_goals
      first
      | exact hm
      | exact hm.aemeasurable
      | exact hfin
      | exact Eventually.of_forall fun _ => ENNReal.ofReal_ne_top
  · rw [integral_withDensity_eq_integral_toReal_smul]
    · exact integral_congr_ae heq
    all_goals
      first
      | exact hm
      | exact hm.aemeasurable
      | exact hfin
      | exact Eventually.of_forall fun _ => ENNReal.ofReal_ne_top

theorem stats_moments (hf : Normalized f) :
    Integrable (fun v : V => v) (lawV f) ∧ (∫ v, v ∂lawV f) = 0 ∧
    Integrable (fun v : V => ‖v‖^2) (lawV f) ∧ (∫ v : V, ‖v‖^2 ∂lawV f) = 3 := by
  have henergy : Integrable (fun v : V => ‖v‖^2 * f v) := by
    by_contra h
    have hz : (∫ v : V, ‖v‖^2 * f v) = 0 := integral_undef h
    rw [hf.energy] at hz
    norm_num at hz
  obtain ⟨hi₁, he₁⟩ := law_moment hf (fun v : V => v)
    (fun v => f v • v) (fun _ => rfl) hf.firstIntegrable
  obtain ⟨hi₂, he₂⟩ := law_moment hf (fun v : V => ‖v‖^2)
    (fun v => ‖v‖^2 * f v)
    (fun v => by simp only [smul_eq_mul, mul_comm]) henergy
  exact ⟨hi₁, he₁.trans hf.momentum, hi₂, he₂.trans hf.energy⟩

end Sample

end Landau
