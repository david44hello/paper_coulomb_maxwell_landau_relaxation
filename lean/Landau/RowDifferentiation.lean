-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Differentiation

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

/-- The time derivative of a jointly C¹ function is its Fréchet derivative along (1,0). -/
private lemma row_partial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E → ℝ} (hg : ContDiff ℝ 1 (fun p : ℝ × E => g p.1 p.2)) (t : ℝ) (x : E) :
    HasDerivAt (fun s : ℝ => g s x)
      (fderiv ℝ (fun p : ℝ × E => g p.1 p.2) (t, x) ((1 : ℝ), (0 : E))) t := by
  have houter : HasFDerivAt (fun p : ℝ × E => g p.1 p.2)
      (fderiv ℝ (fun p : ℝ × E => g p.1 p.2) (t, x)) (t, x) :=
    (hg.differentiable one_ne_zero (t, x)).hasFDerivAt
  have hinner : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, x)) t houter hinner

/-- The time derivative is jointly continuous. -/
private lemma row_partial_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E → ℝ} (hg : ContDiff ℝ 1 (fun p : ℝ × E => g p.1 p.2)) :
    Continuous (fun q : ℝ × E =>
      fderiv ℝ (fun p : ℝ × E => g p.1 p.2) q ((1 : ℝ), (0 : E))) := by
  have hpair : Continuous (fun q : ℝ × E => (q, ((1 : ℝ), (0 : E)))) :=
    continuous_id.prodMk continuous_const
  exact (hg.continuous_fderiv_apply one_ne_zero).comp hpair

/-- Every time slice is continuous. -/
private lemma row_slice_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E → ℝ} (hg : ContDiff ℝ 1 (fun p : ℝ × E => g p.1 p.2)) (t : ℝ) :
    Continuous (g t) := by
  have hpair : Continuous (fun x : E => (t, x)) := continuous_const.prodMk continuous_id
  exact hg.continuous.comp hpair

theorem row_integral_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    {K : Set E} (hk : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K)
    {g : ℝ → E → ℝ} (hg : ContDiff ℝ 1 (fun p : ℝ × E => g p.1 p.2))
    (d : E → ℝ) (hd : ∀ x, HasDerivAt (fun t => g t x) (d x) 0) :
    HasDerivAt (fun t => ∫ x, g t x ∂μ) (∫ x, d x ∂μ) 0 := by
  have hpartial := row_partial_continuous hg
  have hslice : Continuous (fun x : E =>
      fderiv ℝ (fun p : ℝ × E => g p.1 p.2) ((0 : ℝ), x) ((1 : ℝ), (0 : E))) := by
    have hpair : Continuous (fun x : E => ((0 : ℝ), x)) :=
      continuous_const.prodMk continuous_id
    exact hpartial.comp hpair
  have hbox : IsCompact (Icc (-1 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hk
  obtain ⟨C, hC⟩ := hbox.exists_bound_of_continuousOn hpartial.continuousOn
  obtain ⟨B, hB⟩ :=
    hk.exists_bound_of_continuousOn (row_slice_continuous hg 0).continuousOn
  have hint : Integrable (g 0) μ :=
    Integrable.mono' (integrable_const B)
      (row_slice_continuous hg 0).aestronglyMeasurable
      (hs.mono fun x hx => hB x hx)
  have hnhds : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := g) (x₀ := (0 : ℝ)) (s := Icc (-1 : ℝ) 1) (bound := fun _ : E => C)
    (F' := fun t x =>
      fderiv ℝ (fun p : ℝ × E => g p.1 p.2) (t, x) ((1 : ℝ), (0 : E)))
    hnhds
    (Filter.Eventually.of_forall fun t =>
      (row_slice_continuous hg t).aestronglyMeasurable)
    hint
    hslice.aestronglyMeasurable
    (hs.mono fun x hx t ht => hC (t, x) (Set.mk_mem_prod ht hx))
    (integrable_const C)
    (Filter.Eventually.of_forall fun x t _ => row_partial hg t x)
  have hderiv : d = fun x : E =>
      fderiv ℝ (fun p : ℝ × E => g p.1 p.2) ((0 : ℝ), x) ((1 : ℝ), (0 : E)) :=
    funext fun x => (hd x).unique (row_partial hg 0 x)
  rw [hderiv]
  exact hmain.2

end Landau
