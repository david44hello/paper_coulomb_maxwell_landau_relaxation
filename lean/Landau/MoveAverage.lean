-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MeanSlope

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {K : Set E}

def Transform (f : Field n) (T : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ (T ∘ f) ∧ (T = id ∨ T = Real.sqrt ∧ ∀ x, 0 < f x)

theorem moving_average {f : Field n} {T : ℝ → ℝ} (hf : Transform f T)
    (hk : IsCompact K) (hs : ∀ᵐ z ∂μ, z ∈ K)
    (X : ℝ → E → Gas n) (hx : ContDiff ℝ 1 (Function.uncurry X))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {W : E → ℝ}
    (h : ∀ᵐ z ∂μ, a * (deriv (fun t => (T ∘ f) (X t z)) 0)^2 ≤ b * W z) :
    ENNReal.ofReal a * ENNReal.ofReal ((deriv
      (fun t => T (∫ z, f (X t z) ∂μ)) 0)^2) ≤
      ENNReal.ofReal b * (∫⁻ z, ENNReal.ofReal (W z) ∂μ) := by
  let g := fun t z => f (X t z)
  let φ := fun t z => T (g t z)
  have hφ : ContDiff ℝ 1 (Function.uncurry φ) :=
    (hf.2.1.of_le (by simp : (1:ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp hx
  have hg : ContDiff ℝ 1 (Function.uncurry g) :=
    (hf.1.of_le (by simp : (1:ℕ∞ω) ≤ (∞ : ℕ∞ω))).comp hx
  have hT : T = id ∨ T = Real.sqrt ∧ ∀ t z, 0 < g t z := by
    rcases hf.2.2 with he | ⟨he,hp⟩
    · exact Or.inl he
    · exact Or.inr ⟨he,fun _ _ => hp _⟩
  have hslope := mean_slope hk hs hT hg hφ
  have hi : Integrable (fun z => velocity φ z ^ 2) μ :=
    compact_integrable hk hs ((velocity_regular hφ).1.pow 2)
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hslope) _).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' (ENNReal.ofReal b) _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [h] with z hz
  rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb]
  exact ENNReal.ofReal_le_ofReal hz

end Landau
