-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.SoftCut
public import Landau.DualError

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

namespace Soft

variable {n : ℕ} {k α σ Λ ε γ : ℝ} {φ : ℝ → ℝ}

private lemma abs_pairing_le_l2 {f g : Field n}
    (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n)) :
    |pairing f g| ≤
      (eLpNorm f 2 (πN n)).toReal * (eLpNorm g 2 (πN n)).toReal := by
  have hpair : pairing f g = inner ℝ (hf.toLp f) (hg.toLp g) := by
    unfold pairing
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    simp [hx, hy, Real.inner_apply, mul_comm]
  rw [hpair, ← Real.norm_eq_abs]
  calc
    _ ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
      apply norm_inner_le_norm
    _ = _ := by
      rw [Lp.norm_toLp, Lp.norm_toLp]

private lemma pairing_sub_right {f g v : Field n}
    (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n))
    (hv : MemLp v 2 (πN n)) :
    pairing f v - pairing f g = pairing f (v - g) := by
  have hiv : Integrable (fun x => f x * v x) (πN n) :=
    hf.integrable_mul hv
  have hig : Integrable (fun x => f x * g x) (πN n) :=
    hf.integrable_mul hg
  unfold pairing
  rw [← integral_sub hiv hig]
  simp only [Pi.sub_apply, mul_sub]

theorem test_pairing_limit {f g : Field n} (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n))
    (u : ℝ → Field n)
    (hu : ∀ ε : ℝ, 0 < ε → MemLp (u ε) 2 (πN n))
    (hl : Tendsto (fun ε => eLpNorm (u ε - g) 2 (πN n)) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun ε => pairing f (u ε)) (𝓝[>] (0:ℝ)) (𝓝 (pairing f g)) := by
  have hl' : Tendsto
      (fun ε => (eLpNorm (u ε - g) 2 (πN n)).toReal)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl
  have hb : Tendsto
      (fun ε => (eLpNorm f 2 (πN n)).toReal *
        (eLpNorm (u ε - g) 2 (πN n)).toReal)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      hl'.const_mul (eLpNorm f 2 (πN n)).toReal
  refine Metric.tendsto_nhds.mpr ?_
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin, hb.eventually (gt_mem_nhds hδ)]
    with ε hε hlt
  have hv : MemLp (u ε) 2 (πN n) := hu ε hε
  rw [Real.dist_eq, pairing_sub_right hf hg hv]
  exact lt_of_le_of_lt (abs_pairing_le_l2 hf (hv.sub hg)) hlt

end Soft

end Landau
