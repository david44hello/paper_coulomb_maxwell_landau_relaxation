-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.RowDifferentiation
public import Landau.FisherAverage
public import Landau.PositiveRows

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsProbabilityMeasure μ] {K : Set E}

def velocity (φ : ℝ → E → ℝ) (z : E) : ℝ := deriv (fun t => φ t z) 0

theorem velocity_regular {φ : ℝ → E → ℝ}
    (h : ContDiff ℝ 1 (Function.uncurry φ)) :
    Continuous (velocity φ) ∧ ∀ z, HasDerivAt (fun t => φ t z) (velocity φ z) 0 := by
  let d := fun z : E => fderiv ℝ (Function.uncurry φ) (0,z) (1,0)
  have hd (z : E) : HasDerivAt (fun t => φ t z) (d z) 0 := by
    have hh := (h.differentiable (by simp) (0,z)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) z))
    exact hh
  have hv : velocity φ = d := funext fun z => (hd z).deriv
  rw [hv]
  exact ⟨((h.continuous_fderiv (by simp)).comp
    (continuous_const.prodMk continuous_id)).clm_apply continuous_const, hd⟩

theorem compact_integrable (hk : IsCompact K) (hs : ∀ᵐ z ∂μ, z ∈ K)
    {f : E → ℝ} (hf : Continuous f) : Integrable f μ := by
  have hi := hf.continuousOn.integrableOn_compact (μ := μ) hk
  unfold IntegrableOn at hi
  rw [Measure.restrict_eq_self_of_ae_mem hs] at hi
  exact hi

private theorem mean_sum_square {d : E → ℝ} (hi : Integrable d μ)
    (hd : Integrable (fun z => d z ^ 2) μ) :
    (∫ z, d z ∂μ)^2 ≤ ∫ z, d z ^ 2 ∂μ := by
  let b := ∫ z, d z ∂μ
  have hn : 0 ≤ ∫ z, (d z - b)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hl : Integrable (fun z => 2*b*d z) μ := hi.const_mul _
  have hm : Integrable (fun z => d z^2 - 2*b*d z) μ := hd.sub hl
  simp_rw [show ∀ z, (d z - b)^2 = d z^2 - 2*b*d z + b^2 from fun z => by ring] at hn
  rw [integral_add hm (integrable_const _),integral_sub hd hl,integral_const_mul,
    integral_const,probReal_univ,one_smul] at hn
  unfold b at hn
  linarith

/-- Differentiating a fixed probability average contracts both squared
directional derivatives and the corresponding square-root derivatives. -/
theorem mean_slope (hk : IsCompact K) (hs : ∀ᵐ z ∂μ, z ∈ K) {g : ℝ → E → ℝ}
    {T : ℝ → ℝ} (hT : T = id ∨ T = Real.sqrt ∧ ∀ t z, 0 < g t z)
    (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hφ : ContDiff ℝ 1 (Function.uncurry (fun t z => T (g t z)))) :
    (deriv (fun t => T (∫ z, g t z ∂μ)) 0)^2 ≤
      ∫ z, velocity (fun t z => T (g t z)) z ^ 2 ∂μ := by
  rcases hT with rfl | ⟨rfl,hpos⟩
  · obtain ⟨hc,hd⟩ := velocity_regular hg
    have h := row_integral_derivative hk hs (g := g) hg (velocity g) hd
    simp only [id_eq,h.deriv]
    exact mean_sum_square (compact_integrable hk hs hc) (compact_integrable hk hs (hc.pow 2))
  · let r := fun t z => √(g t z)
    let d := velocity r
    obtain ⟨hc,hd⟩ := velocity_regular (φ := r) hφ
    have hr : Continuous (r 0) :=
      (hg.continuous.comp (continuous_const.prodMk continuous_id)).sqrt
    have hg0 : Continuous (g 0) := hg.continuous.comp (continuous_const.prodMk continuous_id)
    have he (t : ℝ) (z : E) : r t z ^ 2 = g t z := Real.sq_sqrt (hpos t z).le
    have hder (z : E) : HasDerivAt (fun t => g t z) (2*(r 0 z*d z)) 0 := by
      have h := (hd z).pow 2
      convert h using 1
      · funext t
        exact (he t z).symm
      · unfold d
        norm_num
        <;> ring
    have hi := row_integral_derivative hk hs (g := g) hg _ hder
    rw [integral_const_mul] at hi
    apply derivative_mean_sqrt (μ := μ) (r 0) d (fun t => ∫ z, g t z ∂μ)
      (compact_integrable hk hs (hr.pow 2)) (compact_integrable hk hs (hc.pow 2))
      (compact_integrable hk hs (hr.mul hc)) _ _ hi
    · simp_rw [he]
    · exact positive_integral (compact_integrable hk hs hg0) (hpos 0)

end Landau
