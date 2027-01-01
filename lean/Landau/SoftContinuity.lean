-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut
public import Landau.DualError
public import Landau.MarkovInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

private lemma pairing_eq_inner {f g : Field n}
    (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n)) :
    pairing f g = inner ℝ (hf.toLp f) (hg.toLp g) := by
  rw [pairing, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx] <;> exact mul_comm (f x) (g x)

private lemma pairing_dist_le {f g v : Field n}
    (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n))
    (hv : MemLp v 2 (πN n)) :
    dist (pairing f v) (pairing g v) ≤
      (eLpNorm (f - g) 2 (πN n)).toReal * ‖hv.toLp v‖ := by
  have hnorm : ‖hf.toLp f - hg.toLp g‖ =
      (eLpNorm (f - g) 2 (πN n)).toReal := by
    rw [Lp.norm_def]
    apply congrArg ENNReal.toReal
    apply eLpNorm_congr_ae
    refine (Lp.coeFn_sub (hf.toLp f) (hg.toLp g)).trans ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    simp only [Pi.sub_apply, hfx, hgx]
  rw [dist_eq_norm, pairing_eq_inner hf hv, pairing_eq_inner hg hv,
    ← inner_sub_left, ← hnorm]
  exact norm_inner_le_norm _ _

private lemma pairing_tendsto_zero {S : Flow n} (hs : Canonical γ S)
    {u v : Field n} (hu : MemLp u 2 (πN n)) (hv : MemLp v 2 (πN n)) :
    Tendsto (fun s => pairing (S s u) v) (𝓝[>] (0 : ℝ))
      (𝓝 (pairing u v)) := by
  change Generated (form γ) S at hs
  have hn : Tendsto
      (fun s => (eLpNorm (S s u - u) 2 (πN n)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hs.strong u hu)
  have hb : Tendsto
      (fun s => (eLpNorm (S s u - u) 2 (πN n)).toReal * ‖hv.toLp v‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using hn.mul_const ‖hv.toLp v‖
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (eLpNorm (S s u - u) 2 (πN n)).toReal * ‖hv.toLp v‖ < δ :=
    hb (Iio_mem_nhds hδ)
  filter_upwards [self_mem_nhdsWithin, hsmall] with s hs0 hsmall'
  have hp : 0 < s := hs0
  have hsu : MemLp (S s u) 2 (πN n) :=
    (hs.contraction 2 (by norm_num) s hp.le u hu).1
  exact lt_of_le_of_lt (pairing_dist_le hsu hu hv) hsmall'

private lemma tendsto_Ici_of_Ioi_pairing {f : ℝ → ℝ}
    (h : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0))) :
    Tendsto f (𝓝[≥] (0 : ℝ)) (𝓝 (f 0)) := by
  rw [Metric.tendsto_nhds] at h ⊢
  intro δ hδ
  have hsmall := h δ hδ
  rw [eventually_nhdsWithin_iff] at hsmall ⊢
  filter_upwards [hsmall] with t ht
  intro ht0
  rcases (show 0 ≤ t from ht0).eq_or_lt with he | hp
  · subst t
    simpa only [dist_self] using hδ
  · exact ht hp

theorem pairing_continuous (theory : MarkovTheory) {S : Flow n} (hs : Canonical γ S)
    {u v : Field n} (hu : MemLp u 2 (πN n)) (hv : MemLp v 2 (πN n)) :
    ContinuousOn (fun s => pairing (S s u) v) (Ici 0) := by
  intro t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with he | hp
  · subst t
    apply tendsto_Ici_of_Ioi_pairing
    change Tendsto (fun s => pairing (S s u) v) (𝓝[>] (0 : ℝ))
      (𝓝 (pairing (S 0 u) v))
    rw [hs.start u]
    exact pairing_tendsto_zero hs hu hv
  · exact (theory.differentiable hs u v hu hv t hp).continuousAt.continuousWithinAt

end Soft

end Landau
