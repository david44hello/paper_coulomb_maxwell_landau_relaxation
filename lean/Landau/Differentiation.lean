-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.NormalDensity

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

theorem smooth_integral_derivative {n : ℕ} {T : ℝ → Gas n → Gas n}
    (hc : ContDiff ℝ 1 (fun p : ℝ × Gas n => T p.1 p.2))
    (hi : ∀ t, MeasurePreserving (T t) (πN n) (πN n))
    {f : Field n} (hf : ContDiff ℝ 1 f) (g : Field n)
    (hder : ∀ x, HasDerivAt (fun t => f (T t x)) (g x) 0) :
    (∫ x, g x ∂πN n) = 0 := by
  letI : IsProbabilityMeasure (πN n) := gas_probability n
  let Φ : ℝ × Gas n → ℝ := fun p => f (T p.1 p.2)
  have hΦ : ContDiff ℝ 1 Φ := hf.comp hc
  let d : ℝ × Gas n → ℝ :=
    fun p => fderiv ℝ Φ p (1, 0)
  have hd : Continuous d :=
    (hΦ.continuous_fderiv (by simp)).clm_apply continuous_const
  let F : ℝ → Gas n → ℝ := fun t x => Φ (t, x)
  let D : ℝ → Gas n → ℝ := fun t x => d (t, x)
  have hpair (t : ℝ) : Continuous (fun x : Gas n => (t, x)) :=
    continuous_const.prodMk continuous_id
  have hF (t : ℝ) : Continuous (F t) :=
    hΦ.continuous.comp (hpair t)
  have hD (t : ℝ) : Continuous (D t) :=
    hd.comp (hpair t)
  have hdiff (t : ℝ) (x : Gas n) :
      HasDerivAt (fun s => F s x) (D t x) t := by
    have hp : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    exact (hΦ.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hp
  have hg : g = D 0 := by
    funext x
    exact (hder x).unique (hdiff 0 x)
  have hK : IsCompact (Icc (-1 : ℝ) 1 ×ˢ shell n) :=
    isCompact_Icc.prod (shell_compact n)
  obtain ⟨C, hC⟩ := (hK.image hd.norm).bddAbove
  have hs : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
    Icc_mem_nhds (by norm_num) (by norm_num)
  have hmeas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) (πN n) :=
    Eventually.of_forall fun t => (hF t).aestronglyMeasurable
  have hint : Integrable (F 0) (πN n) :=
    memLp_one_iff_integrable.mp (shell_bounded (hF 0) 1)
  have hdmeas : AEStronglyMeasurable (D 0) (πN n) :=
    (hD 0).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂πN n, ∀ t ∈ Icc (-1 : ℝ) 1, ‖D t x‖ ≤ C := by
    filter_upwards [gas_shell n] with x hx
    intro t ht
    exact hC ⟨(t, x), ⟨ht, hx⟩, rfl⟩
  have hCint : Integrable (fun _ : Gas n => C) (πN n) :=
    integrable_const C
  have hdiff_ae : ∀ᵐ x ∂πN n, ∀ t ∈ Icc (-1 : ℝ) 1,
      HasDerivAt (fun s => F s x) (D t x) t :=
    Eventually.of_forall fun x t _ => hdiff t x
  have hI := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := πN n) (F := F) (F' := D) (bound := fun _ : Gas n => C)
    hs hmeas hint hdmeas hbound hCint hdiff_ae
  have hconst : (fun t : ℝ => ∫ x, F t x ∂πN n) =
      (fun _ : ℝ => ∫ x, f x ∂πN n) := by
    funext t
    change (∫ x, f (T t x) ∂πN n) = ∫ x, f x ∂πN n
    calc
      (∫ x, f (T t x) ∂πN n) =
          ∫ x, f x ∂Measure.map (T t) (πN n) :=
        (integral_map (hi t).measurable.aemeasurable
          hf.continuous.aestronglyMeasurable).symm
      _ = ∫ x, f x ∂πN n := by rw [(hi t).map_eq]
  have hzero := hI.2
  rw [hconst] at hzero
  rw [hg]
  exact hzero.unique (hasDerivAt_const (0 : ℝ) (∫ x, f x ∂πN n))

end Landau
