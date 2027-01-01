-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.CorePassage
public import Landau.TimeEnergy

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff
namespace ClosureForm
variable {n : ℕ} {q : Field n → ℝ≥0∞}

private lemma support_inner_sub {f g v : Field n}
    (hg : MemLp g 2 (πN n)) (hf : MemLp f 2 (πN n))
    (hv : MemLp v 2 (πN n)) :
    inner ℝ (hg.toLp g) (hv.toLp v - hf.toLp f) =
      ∫ x, g x * (v x - f x) ∂πN n := by
  rw [← MemLp.toLp_sub, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg.coeFn_toLp, (hv.sub hf).coeFn_toLp] with x hx hy
  simp only [hx, hy, Pi.sub_apply, Real.inner_apply, mul_comm]

private lemma support_toLp_tendsto {u : ℕ → Field n} {v : Field n}
    (hu : ∀ k, MemLp (u k) 2 (πN n)) (hv : MemLp v 2 (πN n))
    (hlim : Tendsto (fun k => eLpNorm (u k - v) 2 (πN n)) atTop (𝓝 0)) :
    Tendsto (fun k => (hu k).toLp (u k)) atTop (𝓝 (hv.toLp v)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim

private lemma support_pair_tendsto {u : ℕ → Field n} {f g v : Field n}
    (hu : ∀ k, MemLp (u k) 2 (πN n)) (hv : MemLp v 2 (πN n))
    (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n))
    (hlim : Tendsto (fun k => eLpNorm (u k - v) 2 (πN n)) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, g x * (u k x - f x) ∂πN n) atTop
      (𝓝 (∫ x, g x * (v x - f x) ∂πN n)) := by
  have hLp := support_toLp_tendsto hu hv hlim
  have hgc : Tendsto (fun _ : ℕ => hg.toLp g) atTop (𝓝 (hg.toLp g)) :=
    tendsto_const_nhds
  have hfc : Tendsto (fun _ : ℕ => hf.toLp f) atTop (𝓝 (hf.toLp f)) :=
    tendsto_const_nhds
  have hp : Tendsto
      (fun k => inner ℝ (hg.toLp g) ((hu k).toLp (u k) - hf.toLp f))
      atTop (𝓝 (inner ℝ (hg.toLp g) (hv.toLp v - hf.toLp f))) :=
    hgc.inner (hLp.sub hfc)
  simpa only [support_inner_sub] using hp

theorem extend_support (Q : Field n → ℝ≥0∞) (recover : Recovery Q)
    {f g : Field n} (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n))
    (a : ℝ) (smooth : ∀ v : Field n, ContDiff ℝ ∞ v →
      a ≤ (Q v).toReal + 2 * (∫ x, g x * (v x - f x) ∂πN n)) :
    ∀ v : Field n, MemLp v 2 (πN n) → relaxedForm Q v ≠ ⊤ →
      a ≤ (relaxedForm Q v).toReal + 2 * (∫ x, g x * (v x - f x) ∂πN n) := by
  intro v hv hq
  obtain ⟨u, hs, hlim, hcost⟩ := recover v hv hq
  have hu : ∀ k, MemLp (u k) 2 (πN n) :=
    fun k => shell_bounded (hs k).continuous 2
  have hpair := support_pair_tendsto hu hv hf hg hlim
  have hreal : Tendsto (fun k => (Q (u k)).toReal) atTop
      (𝓝 (relaxedForm Q v).toReal) :=
    (ENNReal.tendsto_toReal hq).comp hcost
  have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) :=
    tendsto_const_nhds
  exact ge_of_tendsto (hreal.add (htwo.mul hpair))
    (Eventually.of_forall fun k => smooth (u k) (hs k))

end ClosureForm

end Landau
