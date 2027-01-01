-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

theorem pass_entropy {H : ℕ → ℝ → ℝ≥0∞} {D : ℕ → ℝ → ℝ≥0∞}
    {G E : ℝ → ℝ≥0∞} {s t : ℝ}
    (laws : ∀ k, H k t + (∫⁻ r in Ioc s t, D k r) ≤ H k s)
    (meas : ∀ k, Measurable (D k))
    (init : Tendsto (fun k => H k s) atTop (𝓝 (G s)))
    (final : G t ≤ liminf (fun k => H k t) atTop)
    (prod : ∀ᵐ r ∂volume.restrict (Ioc s t), E r ≤ liminf (fun k => D k r) atTop) :
    G t + (∫⁻ r in Ioc s t, E r) ≤ G s := by
  have hprod :
      (∫⁻ r in Ioc s t, E r) ≤
        liminf (fun k => ∫⁻ r in Ioc s t, D k r) atTop := by
    calc
      _ ≤ ∫⁻ r in Ioc s t, liminf (fun k => D k r) atTop :=
        lintegral_mono_ae prod
      _ ≤ _ := lintegral_liminf_le meas
  calc
    G t + (∫⁻ r in Ioc s t, E r)
        ≤ liminf (fun k => H k t) atTop +
          liminf (fun k => ∫⁻ r in Ioc s t, D k r) atTop :=
      add_le_add final hprod
    _ ≤ liminf (fun k => H k t + (∫⁻ r in Ioc s t, D k r)) atTop := by
      apply ENNReal.le_liminf_add
    _ ≤ liminf (fun k => H k s) atTop :=
      liminf_le_liminf (Eventually.of_forall laws)
    _ = G s := init.liminf_eq

theorem monotone_production_pass {D : ℕ → ℝ → ℝ≥0∞} {s t : ℝ} {A B : ℝ≥0∞}
    (laws : ∀ k, B + (∫⁻ r in Ioc s t, D k r) ≤ A)
    (meas : ∀ k, Measurable (D k)) (mono : Monotone D) :
    B + (∫⁻ r in Ioc s t, ⨆ k, D k r) ≤ A := by
  rw [lintegral_iSup meas mono, ENNReal.add_iSup]
  exact iSup_le laws

end Landau
