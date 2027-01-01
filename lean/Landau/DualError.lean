-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Pairing

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma pairing_le_l2 {n : ℕ} {f g : Field n}
    (hf : MemLp f 2 (πN n)) (hg : MemLp g 2 (πN n)) :
    pairing f g ≤
      (eLpNorm f 2 (πN n)).toReal * (eLpNorm g 2 (πN n)).toReal := by
  calc
    pairing f g = inner ℝ (hf.toLp f) (hg.toLp g) := by
      rw [pairing, MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
      rw [hx, hy] <;> exact mul_comm (f x) (g x)
    _ ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ = (eLpNorm f 2 (πN n)).toReal *
        (eLpNorm g 2 (πN n)).toReal := by
      rw [Lp.norm_toLp, Lp.norm_toLp]

private lemma stepError_memLp {n : ℕ} {S : Flow n} {γ : ℝ}
    (hs : Canonical γ S) {v g : Field n} (hv : hasGenerator S v g)
    {δ : ℝ} (hδ : 0 < δ) :
    MemLp (stepError S v g δ) 2 (πN n) := by
  have hS : Generated (form γ) S := hs
  have hSv := (hS.contraction 2 (by norm_num) δ hδ.le v hv.1).1
  unfold stepError
  exact ((hSv.sub hv.1).const_smul δ⁻¹).sub hv.2.1

private lemma stepError_norm_tendsto {n : ℕ} {S : Flow n}
    {v g : Field n} (hv : hasGenerator S v g) :
    Tendsto
      (fun δ : ℝ => (eLpNorm (stepError S v g δ) 2 (πN n)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa only [Function.comp_def, ENNReal.toReal_zero, stepError] using
    (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp hv.2.2

theorem dual_error {n : ℕ} {S : Flow n} {γ : ℝ} (hs : Canonical γ S)
    {u v g : Field n} (hu : MemLp u 2 (πN n)) (hv : hasGenerator S v g)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ s, 0 ≤ s → pairing (S s u) (stepError S v g δ) ≤ ε := by
  have hS : Generated (form γ) S := hs
  have hlim := stepError_norm_tendsto hv
  have hprod : Tendsto
      (fun δ : ℝ => (eLpNorm u 2 (πN n)).toReal *
        (eLpNorm (stepError S v g δ) 2 (πN n)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      hlim.const_mul (eLpNorm u 2 (πN n)).toReal
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (eLpNorm u 2 (πN n)).toReal *
        (eLpNorm (stepError S v g δ) 2 (πN n)).toReal < ε :=
    hprod.eventually (gt_mem_nhds he)
  filter_upwards [self_mem_nhdsWithin, hsmall] with δ hδ hδε
  have hpos : 0 < δ := hδ
  have herr := stepError_memLp hs hv hpos
  intro s hs₀
  obtain ⟨hsu, hcontract⟩ := hS.contraction 2 (by norm_num) s hs₀ u hu
  calc
    pairing (S s u) (stepError S v g δ)
        ≤ (eLpNorm (S s u) 2 (πN n)).toReal *
          (eLpNorm (stepError S v g δ) 2 (πN n)).toReal :=
      pairing_le_l2 hsu herr
    _ ≤ (eLpNorm u 2 (πN n)).toReal *
          (eLpNorm (stepError S v g δ) 2 (πN n)).toReal :=
      mul_le_mul_of_nonneg_right
        (ENNReal.toReal_mono hu.eLpNorm_lt_top.ne hcontract) ENNReal.toReal_nonneg
    _ ≤ ε := hδε.le

end Landau
