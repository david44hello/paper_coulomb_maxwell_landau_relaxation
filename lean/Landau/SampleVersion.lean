-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SampleDefs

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

open MeasureTheory.Measure in
theorem event_ae (hf : Normalized f) {a' b' : V → ℝ}
    (ha : a =ᵐ[lawV f] a') (hb : b =ᵐ[lawV f] b') (n : ℕ) (δ r t : ℝ) :
    (sampleLaw n f).real (accepted n a b δ r t) =
    (sampleLaw n f).real (accepted n a' b' δ r t) := by
  letI : IsProbabilityMeasure (lawV f) := law_probability hf
  have hab : ∀ᵐ u ∂lawV f, a u = a' u ∧ b u = b' u :=
    Filter.Eventually.and ha hb
  have hall : ∀ᵐ v ∂sampleLaw n f, ∀ i : Idx n,
      a (v i) = a' (v i) ∧ b (v i) = b' (v i) := by
    apply ae_all_iff.mpr
    intro i
    have hproj : QuasiMeasurePreserving (fun v : Gas n => v i)
        (Measure.pi (fun _ : Idx n => lawV f)) (lawV f) := by
      apply quasiMeasurePreserving_eval
    exact hproj.ae hab
  have heq : accepted n a b δ r t =ᵐ[sampleLaw n f] accepted n a' b' δ r t := by
    filter_upwards [hall] with v hv
    have hea : empirical a v = empirical a' v := by
      unfold empirical
      exact congrArg (fun s : ℝ => s / Count n)
        (Finset.sum_congr rfl (fun i _ => (hv i).1))
    have heb : empirical b v = empirical b' v := by
      unfold empirical
      exact congrArg (fun s : ℝ => s / Count n)
        (Finset.sum_congr rfl (fun i _ => (hv i).2))
    change (sampleStats v ∈ tempWindow δ ∧ r ≤ empirical a v ∧ empirical b v ≤ t) ↔
      (sampleStats v ∈ tempWindow δ ∧ r ≤ empirical a' v ∧ empirical b' v ≤ t)
    rw [hea, heb]
  exact congrArg ENNReal.toReal (measure_congr heq)

end Sample

end Landau
