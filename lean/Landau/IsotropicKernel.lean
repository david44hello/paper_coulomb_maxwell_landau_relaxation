-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Isotropy
public import Landau.GasReference

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

namespace Isotropic
variable {n : ℕ}

private theorem preserved_lintegral {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {g : α → β}
    (hg : MeasurePreserving g μ ν)
    (f : β → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ a, f (g a) ∂μ) = ∫⁻ b, f b ∂ν := by
  rw [← lintegral_map hf hg.measurable, hg.map_eq]

private theorem probability_lintegral_swap {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β}
    (hμ : IsProbabilityMeasure μ) (hν : IsProbabilityMeasure ν)
    (g : α → β → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) :
    (∫⁻ a, (∫⁻ b, g a b ∂ν) ∂μ) =
      ∫⁻ b, (∫⁻ a, g a b ∂μ) ∂ν := by
  letI : IsProbabilityMeasure μ := hμ
  letI : IsProbabilityMeasure ν := hν
  exact lintegral_lintegral_swap hg.aemeasurable

private theorem shell_average_const (A : Average n)
    (trans : ∀ {x y : Gas n}, x ∈ shell n → y ∈ shell n → ∃ U : Op n, Orth U ∧ move U x = y)
    {x y : Gas n} (hx : x ∈ shell n) (hy : y ∈ shell n)
    (f : Gas n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ U, f (move U x) ∂A.μ) = ∫⁻ U, f (move U y) ∂A.μ := by
  obtain ⟨R, hR, hxy⟩ := trans hx hy
  have hpair : Measurable (fun U : Op n => (U, x)) :=
    measurable_id.prodMk measurable_const
  have hmx : Measurable (fun U : Op n => f (move U x)) :=
    hf.comp ((move_measurable n).comp hpair)
  rw [← hxy]
  exact (preserved_lintegral (A.right R hR)
    (fun U : Op n => f (move U x)) hmx).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem shell_average (A : Average n)
    (trans : ∀ {x y : Gas n}, x ∈ shell n → y ∈ shell n → ∃ U : Op n, Orth U ∧ move U x = y)
    (pres : ∀ U : Op n, Orth U → MeasurePreserving (move U) (πN n) (πN n))
    {x : Gas n} (hx : x ∈ shell n) (f : Gas n → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ U, f (move U x) ∂A.μ) = ∫⁻ y, f y ∂πN n := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  letI : IsProbabilityMeasure A.μ := A.prob
  have hm : Measurable (Function.uncurry
      (fun (U : Op n) (y : Gas n) => f (move U y))) :=
    hf.comp (move_measurable n)
  calc
    (∫⁻ U, f (move U x) ∂A.μ)
        = ∫⁻ _y, (∫⁻ U, f (move U x) ∂A.μ) ∂πN n := by
            simp only [lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ y, (∫⁻ U, f (move U y) ∂A.μ) ∂πN n := by
          apply lintegral_congr_ae
          filter_upwards [gas_shell n] with y hy
          exact shell_average_const A trans hx (show y ∈ shell n from hy) f hf
    _ = ∫⁻ U, (∫⁻ y, f (move U y) ∂πN n) ∂A.μ := by
          exact (probability_lintegral_swap A.prob (gas_probability n)
            (fun (U : Op n) (y : Gas n) => f (move U y)) hm).symm
    _ = ∫⁻ _U, (∫⁻ y, f y ∂πN n) ∂A.μ := by
          apply lintegral_congr_ae
          filter_upwards [A.support] with U hU
          exact preserved_lintegral (pres U hU) f hf
    _ = ∫⁻ y, f y ∂πN n := by
          simp only [lintegral_const, measure_univ, mul_one]

end Isotropic

end Landau
