-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.WindowIntegrable

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem raw_product {n : ℕ} {f : V → ℝ} (hf : Normalized f) :
    sampleLaw n f = (Measure.pi (fun _ : Idx n => (volume : Measure V))).withDensity
      (fun x => ENNReal.ofReal (raw f x)) := by
  haveI := law_probability hf
  obtain ⟨hi,_,hp⟩ := raw_integrable (n := n) hf
  unfold sampleLaw
  apply Measure.pi_eq
  intro s hs
  have hm (i : Idx n) : lawV f (s i) = ENNReal.ofReal (∫ v in s i, f v) := by
    rw [lawV,withDensity_apply _ (hs i)]
    exact (ofReal_integral_eq_lintegral_ofReal (density_integrable hf.density).integrableOn
      (ae_restrict_of_ae hf.density.nonneg)).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_restrict_of_ae hp),
    Measure.restrict_pi_pi]
  simp_rw [hm]
  have he : (∫ x, raw f x ∂Measure.pi (fun i : Idx n => (volume : Measure V).restrict (s i))) =
      ∏ i, ∫ v in s i, f v := by
    unfold raw
    apply integral_fintype_prod_eq_prod (μ := fun i : Idx n => (volume : Measure V).restrict (s i))
      (f := fun _ : Idx n => f)
    all_goals exact fun _ => (density_integrable hf.density).integrableOn
  rw [he]
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ =>
    integral_nonneg_of_ae (ae_restrict_of_ae hf.density.nonneg))

end Landau
