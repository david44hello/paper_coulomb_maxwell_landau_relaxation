-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut
public import Landau.Integration

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

private lemma restricted_integral_derivative {s : Set (Gas n)}
    (F : ℝ × Gas n → ℝ) (hF : ContDiff ℝ 1 F)
    (g : Field n)
    (hg : ∀ x, HasDerivAt (fun t : ℝ => F (t, x)) (g x) 0)
    (c : ℝ) (hc : ∀ t : ℝ, (∫ x in s, F (t, x) ∂πN n) = c) :
    (∫ x in s, g x ∂πN n) = 0 := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  let μ := (πN n).restrict s
  let D : ℝ × Gas n → ℝ :=
    fun p => fderiv ℝ F p (1, (0 : Gas n))
  have hD : Continuous D :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hslice (t : ℝ) : Continuous (fun x : Gas n => (t, x)) :=
    continuous_const.prodMk continuous_id
  have hcont (t : ℝ) : Continuous (fun x : Gas n => F (t, x)) :=
    hF.continuous.comp (hslice t)
  have hder (t : ℝ) (x : Gas n) :
      HasDerivAt (fun u : ℝ => F (u, x)) (D (t, x)) t := by
    have hline : HasDerivAt (fun u : ℝ => (u, x)) (1, (0 : Gas n)) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    exact ((hF.differentiable (by simp)) (t, x)).hasFDerivAt.comp_hasDerivAt t hline
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ shell n) :=
    isCompact_Icc.prod (shell_compact n)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hD.continuousOn
  have hmem : ∀ᵐ x ∂μ, x ∈ shell n :=
    ae_restrict_of_ae (gas_shell n)
  have hbound : ∀ᵐ x ∂μ, ∀ t ∈ Icc (-1 : ℝ) 1, ‖D (t, x)‖ ≤ C := by
    filter_upwards [hmem] with x hx
    intro t ht
    exact hC (t, x) ⟨ht, hx⟩
  have h0 : Integrable (fun x => F (0, x)) μ :=
    (memLp_one_iff_integrable.mp (shell_bounded (hcont 0) 1)).restrict
  have hnhds : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  have hint :
      HasDerivAt (fun t : ℝ => ∫ x, F (t, x) ∂μ)
        (∫ x, D (0, x) ∂μ) 0 := by
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ)
      (F := fun (t : ℝ) (x : Gas n) => F (t, x))
      (F' := fun (t : ℝ) (x : Gas n) => D (t, x))
      (bound := fun _ => C)
      hnhds
      (Eventually.of_forall fun t => (hcont t).aestronglyMeasurable)
      h0
      (hD.comp (hslice 0)).aestronglyMeasurable
      hbound
      (integrable_const C)
      (Eventually.of_forall fun x t _ => hder t x)).2
  have hconst : (fun t : ℝ => ∫ x, F (t, x) ∂μ) = fun _ : ℝ => c :=
    funext hc
  rw [hconst] at hint
  have heq : g = fun x => D (0, x) :=
    funext fun x => (hg x).unique (hder 0 x)
  rw [heq]
  exact hint.unique (hasDerivAt_const (0 : ℝ) c)

private lemma angular_derivative_one (i j : Idx n) (a : Fin 3)
    (x : Gas n) {f : Field n} (hf : ContDiff ℝ 1 f) :
    HasDerivAt (fun t => f (turn i j a t x))
      (along (pairDirection i j a) f x) 0 := by
  have h := ((hf.differentiable (by simp)) (turn i j a 0 x)).hasFDerivAt.comp_hasDerivAt
    0 (turn_speed i j a x)
  simpa only [Function.comp_def, turn_zero, along] using h

theorem invariant_derivative (i j : Idx n) (a : Fin 3)
    {s : Set (Gas n)} (hs : MeasurableSet s) (hi : ∀ t, turn i j a t ⁻¹' s = s)
    {f : Field n} (hf : ContDiff ℝ 1 f) :
    (∫ x in s, along (pairDirection i j a) f x ∂πN n) = 0 := by
  refine restricted_integral_derivative (s := s)
    (fun p : ℝ × Gas n => f (turn i j a p.1 p.2))
    (hf.comp (smooth_turn i j a))
    (along (pairDirection i j a) f)
    (fun x => angular_derivative_one i j a x hf)
    (∫ x in s, f x ∂πN n) ?_
  intro t
  have hp : MeasurePreserving (turn i j a t)
      ((πN n).restrict s) ((πN n).restrict s) := by
    have h := turn_invariant i j a t
    refine ⟨h.measurable, ?_⟩
    apply Measure.ext
    intro u hu
    rw [Measure.map_apply h.measurable hu,
      Measure.restrict_apply (h.measurable hu), Measure.restrict_apply hu]
    have he : (Measure.map (turn i j a t) (πN n)) (u ∩ s) =
        (πN n) (u ∩ s) := by
      rw [h.map_eq]
    rw [Measure.map_apply h.measurable (hu.inter hs), Set.preimage_inter, hi t] at he
    exact he
  calc
    (∫ x in s, f (turn i j a t x) ∂πN n) =
        ∫ y, f y ∂Measure.map (turn i j a t) ((πN n).restrict s) := by
      rw [integral_map hp.measurable.aemeasurable hf.continuous.aestronglyMeasurable]
    _ = ∫ x in s, f x ∂πN n := by rw [hp.map_eq]

end Soft

end Landau
