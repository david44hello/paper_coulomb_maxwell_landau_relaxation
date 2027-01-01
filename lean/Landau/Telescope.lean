-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RowMeasure

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

variable {n : ℕ}

def level3 (C : Spectrum) (f : Field n) (T : ℝ → ℝ) (u v w : Row n) :=
  rowSlope [u,v] w (fun z => T (f (assemble C u v z)))

def level2 (C : Spectrum) (f : Field n) (T : ℝ → ℝ) (u v : Row n) :=
  rowSlope [u] v (fun z => T (rowMean C f u z))

def level1 (C : Spectrum) (f : Field n) (T : ℝ → ℝ) (u : Row n) :=
  rowSlope [] u (fun z => T (rowMeanOne C f z))

def two (G : Row n → Row n → ℝ≥0∞) :=
  ∫⁻ u, ∫⁻ v, G u v ∂rowLaw [u] ∂rowLaw []

private theorem measurable_partial {X : Type} [MeasurableSpace X] {f : X → X → ℝ}
    (hf : Measurable (fun z : X × X => f z.1 z.2)) {ψ : ℝ → ℝ≥0∞} (hm : Measurable ψ)
    (u : X) : Measurable (fun v => ψ (f u v)) :=
  hm.comp (hf.comp (measurable_prodMk_left (x := u)))

set_option maxHeartbeats 300000 in
/-- The last two conditional estimates, for an arbitrary nonnegative convex
integrand. Only measurability of the marginal terms is needed to add them. -/
theorem telescope_different (C : Spectrum) {f : Field n} (hf : Continuous f)
    (T : ℝ → ℝ) {ψ₁ ψ₂ ψ₃ : ℝ → ℝ≥0∞} (hm₁ : Measurable ψ₁) (hm₂ : Measurable ψ₂) (a b : ℝ)
    (h3 : ∀ᵐ u ∂rowLaw ([] : List (Row n)), ∀ᵐ v ∂rowLaw [u],
      (∫⁻ w, ψ₃ (f (assemble C u v w)) ∂rowLaw [u,v]) ≤
        ψ₂ (rowMean C f u v) + ENNReal.ofReal b * (∫⁻ w, level3 C f T u v w ∂rowLaw [u,v]))
    (h2 : ∀ᵐ u ∂rowLaw ([] : List (Row n)),
      (∫⁻ v, ψ₂ (rowMean C f u v) ∂rowLaw [u]) ≤
        ψ₁ (rowMeanOne C f u) + ENNReal.ofReal a * (∫⁻ v, level2 C f T u v ∂rowLaw [u])) :
    three (fun u v w => ψ₃ (f (assemble C u v w))) ≤
      oneRow (fun u => ψ₁ (rowMeanOne C f u)) + ENNReal.ofReal a * two (level2 C f T) +
      ENNReal.ofReal b * three (level3 C f T) := by
  have hB (u : Row n) : Measurable (fun v => ψ₂ (rowMean C f u v)) :=
    measurable_partial (f := rowMean C f) (rowMean_measurable C hf) hm₂ u
  have hA : Measurable (fun u => ψ₁ (rowMeanOne C f u)) :=
    hm₁.comp (rowMeanOne_measurable C hf)
  have hAB : Measurable (fun u : Row n => ∫⁻ v, ψ₂ (rowMean C f u v) ∂rowLaw [u]) := by
    have hpair := hm₂.comp (rowMean_measurable C hf)
    have h := (hpair.comp (measurable_fst.prodMk direction_pair_measurable)).lintegral_prod_right'
      (ν := ProbabilityTheory.stdGaussian (Row n))
    have hmap (u : Row n) :
        (∫⁻ v, ψ₂ (rowMean C f u v) ∂rowLaw [u]) =
          ∫⁻ v, ψ₂ (rowMean C f u (direction [u] v)) ∂ProbabilityTheory.stdGaussian (Row n) :=
      lintegral_map (hB u) (row_measurable _)
    simp_rw [hmap]
    exact h
  have hinner (u : Row n) (hu : ∀ᵐ v ∂rowLaw [u],
      (∫⁻ w, ψ₃ (f (assemble C u v w)) ∂rowLaw [u,v]) ≤ ψ₂ (rowMean C f u v) +
        ENNReal.ofReal b * (∫⁻ w, level3 C f T u v w ∂rowLaw [u,v])) :
      (∫⁻ v, ∫⁻ w, ψ₃ (f (assemble C u v w)) ∂rowLaw [u,v] ∂rowLaw [u]) ≤
        (∫⁻ v, ψ₂ (rowMean C f u v) ∂rowLaw [u]) +
        ENNReal.ofReal b * ∫⁻ v, ∫⁻ w, level3 C f T u v w ∂rowLaw [u,v] ∂rowLaw [u] := by
    have h := lintegral_mono_ae hu
    rw [lintegral_add_left (hB u), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h
    exact h
  have hlast := lintegral_mono_ae (h3.mono hinner)
  rw [lintegral_add_left hAB, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hlast
  have hmid := lintegral_mono_ae h2
  rw [lintegral_add_left hA, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hmid
  exact hlast.trans (add_le_add hmid le_rfl)

theorem telescope_rows (C : Spectrum) {f : Field n} (hf : Continuous f)
    (T : ℝ → ℝ) {ψ : ℝ → ℝ≥0∞} (hm : Measurable ψ) (a b : ℝ)
    (h3 : ∀ᵐ u ∂rowLaw ([] : List (Row n)), ∀ᵐ v ∂rowLaw [u],
      (∫⁻ w, ψ (f (assemble C u v w)) ∂rowLaw [u,v]) ≤
        ψ (rowMean C f u v) + ENNReal.ofReal b * (∫⁻ w, level3 C f T u v w ∂rowLaw [u,v]))
    (h2 : ∀ᵐ u ∂rowLaw ([] : List (Row n)),
      (∫⁻ v, ψ (rowMean C f u v) ∂rowLaw [u]) ≤
        ψ (rowMeanOne C f u) + ENNReal.ofReal a * (∫⁻ v, level2 C f T u v ∂rowLaw [u])) :
    three (fun u v w => ψ (f (assemble C u v w))) ≤
      oneRow (fun u => ψ (rowMeanOne C f u)) + ENNReal.ofReal a * two (level2 C f T) +
      ENNReal.ofReal b * three (level3 C f T) := by
  exact telescope_different C hf T hm hm a b h3 h2

end Landau
