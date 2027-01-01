-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.Signature

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped NNReal in
private lemma norm_square_lintegral_eq {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {u : Ω → E}
    (hu : MemLp u 2 μ) :
    (∫⁻ x, ENNReal.ofReal (‖u x‖^2) ∂μ) =
      ENNReal.ofReal ((eLpNorm u 2 μ).toReal ^ 2) := by
  have h0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have ht : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h2 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  have hnorm (x : E) : ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
    simp
  have hm : AEStronglyMeasurable u μ := hu.aestronglyMeasurable
  have hfin : eLpNorm u 2 μ ≠ ∞ := hu.eLpNorm_ne_top
  have hs : eLpNorm u 2 μ =
      (∫⁻ x, ENNReal.ofReal (‖u x‖^2) ∂μ) ^ (1 / ((2 : ℕ) : ℝ)) := by
    simp only [eLpNorm, hm, if_true, h0, ht, if_false, eLpNorm', h2,
      ENNReal.rpow_natCast, ENNReal.ofReal_pow (norm_nonneg _),
      hnorm, one_div]
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hfin, hs, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul]
  norm_num

private lemma norm_square_triangle {Ω E : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {u v : Ω → E}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    (eLpNorm u 2 μ).toReal ≤
      (eLpNorm (u - v) 2 μ).toReal + (eLpNorm v 2 μ).toReal := by
  have huv := hu.sub hv
  have huvfin : eLpNorm (u - v) 2 μ ≠ ∞ := by
    first
    | exact huv.eLpNorm_lt_top.ne
    | exact huv.eLpNorm_ne_top
    | exact ne_of_lt huv
  have hvfin : eLpNorm v 2 μ ≠ ∞ := by
    first
    | exact hv.eLpNorm_lt_top.ne
    | exact hv.eLpNorm_ne_top
    | exact ne_of_lt hv
  have hle : eLpNorm ((u - v) + v) 2 μ ≤
      eLpNorm (u - v) 2 μ + eLpNorm v 2 μ := by
    apply eLpNorm_add_le
    all_goals
      first
      | exact huv.aestronglyMeasurable
      | exact hv.aestronglyMeasurable
      | norm_num
  rw [sub_add_cancel] at hle
  rw [← ENNReal.toReal_add huvfin hvfin]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨huvfin, hvfin⟩) hle

theorem norm_square_tendsto {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} (f : ℕ → Ω → E) (g : Ω → E)
    (hf : ∀ k, MemLp (f k) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun k => eLpNorm (f k - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (‖f k x‖^2) ∂μ)
      atTop (𝓝 (∫⁻ x, ENNReal.ofReal (‖g x‖^2) ∂μ)) := by
  have hd : Tendsto (fun k => (eLpNorm (f k - g) 2 μ).toReal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp h
  have hc : Tendsto (fun _ : ℕ => (eLpNorm g 2 μ).toReal)
      atTop (𝓝 (eLpNorm g 2 μ).toReal) :=
    tendsto_const_nhds
  have hn : Tendsto (fun k => (eLpNorm (f k) 2 μ).toReal)
      atTop (𝓝 (eLpNorm g 2 μ).toReal) := by
    have hl := hc.sub hd
    have hr := hd.add hc
    rw [sub_zero] at hl
    rw [zero_add] at hr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr ?_ ?_
    · intro k
      apply sub_le_iff_le_add'.mpr
      have hle := norm_square_triangle hg (hf k)
      rw [← neg_sub (f k) g, eLpNorm_neg] at hle
      exact hle
    · intro k
      exact norm_square_triangle (hf k) hg
  have heq : (fun k => ∫⁻ x, ENNReal.ofReal (‖f k x‖^2) ∂μ) =
      (fun k => ENNReal.ofReal ((eLpNorm (f k) 2 μ).toReal ^ 2)) :=
    funext fun k => norm_square_lintegral_eq (hf k)
  rw [heq, norm_square_lintegral_eq hg]
  exact (ENNReal.continuous_ofReal.tendsto _).comp (hn.pow 2)

end Landau
