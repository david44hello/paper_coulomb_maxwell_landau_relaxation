-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkovInputs

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

private lemma positive_mix_bounds (i : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    level i ≤ (1 - level i) * y + level i ∧
    (1 - level i) * y + level i ≤ y + 1 := by
  have hi := level_range i
  constructor
  · exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hi.2) hy)
  · exact add_le_add (mul_le_of_le_one_left hy (sub_le_self _ hi.1.le)) hi.2

private lemma positive_entropy_bound {t y : ℝ} (ht : 0 < t) (hb : t ≤ y + 1) :
    ‖t * log t‖ ≤ (y + 1)^2 + 1 := by
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hl := eta_nonnegative ht.le
    unfold eta at hl
    linarith [sq_nonneg (y + 1)]
  · have hu := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht) ht.le
    have hs := mul_self_le_mul_self ht.le hb
    nlinarith

private lemma positive_scaled_L1 {n : ℕ} {u : Field n}
    (hu : Integrable u (πN n)) (hl : Tendsto level atTop (𝓝 0)) :
    Tendsto (fun i => eLpNorm (level i • u) 1 (πN n)) atTop (𝓝 0) := by
  have hfin : eLpNorm u 1 (πN n) ≠ ⊤ :=
    (memLp_one_iff_integrable.mpr hu).eLpNorm_ne_top
  have heq (i : ℕ) :
      eLpNorm (level i • u) 1 (πN n) =
        ENNReal.ofReal (‖level i‖ * (eLpNorm u 1 (πN n)).toReal) := by
    have hn : ENNReal.ofReal ‖level i‖ = ‖level i‖ₑ := by
      change ENNReal.ofReal (‖level i‖₊ : ℝ≥0∞).toReal =
        (‖level i‖₊ : ℝ≥0∞)
      exact ENNReal.ofReal_toReal ENNReal.coe_ne_top
    rw [eLpNorm_const_smul, ENNReal.ofReal_mul (norm_nonneg (level i)),
      ENNReal.ofReal_toReal hfin, hn]
  simp only [heq]
  simpa only [Function.comp_def, norm_zero, zero_mul, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto _).comp
      (hl.norm.mul_const (eLpNorm u 1 (πN n)).toReal)

private lemma positive_entropy_convergence {n : ℕ} {F : Field n}
    {G : ℕ → Field n} (hh : FiniteH (πN n) F) (hm : MemLp F 2 (πN n))
    (hg : ∀ i, Measurable (G i))
    (hb : ∀ i, ∀ᵐ x ∂πN n, 0 < G i x ∧ G i x ≤ F x + 1)
    (hl : ∀ x, Tendsto (fun i => G i x) atTop (𝓝 (F x))) :
    (∀ i, FiniteH (πN n) (G i)) ∧
      Tendsto (fun i => entropy (G i)) atTop (𝓝 (entropy F)) := by
  letI := gas_probability n
  let B : Field n := fun x => (F x + 1)^2 + 1
  have hp : MemLp (fun x => F x + 1) 2 (πN n) :=
    hm.add (memLp_const (1 : ℝ))
  have hsq : Integrable (fun x => (F x + 1)^2) (πN n) := by
    exact (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).mp hp
  have hB : Integrable B (πN n) :=
    hsq.add (integrable_const (1 : ℝ))
  have hc : Continuous (fun t : ℝ => t * log t) :=
    Real.continuous_mul_log
  have hmeas (i : ℕ) :
      AEStronglyMeasurable (fun x => G i x * log (G i x)) (πN n) :=
    (hc.measurable.comp (hg i)).aestronglyMeasurable
  have hbound (i : ℕ) :
      ∀ᵐ x ∂πN n, ‖G i x * log (G i x)‖ ≤ B x := by
    filter_upwards [hb i] with x hx
    exact positive_entropy_bound hx.1 hx.2
  have hfin (i : ℕ) : FiniteH (πN n) (G i) :=
    hB.mono' (hmeas i) (hbound i)
  refine ⟨hfin, ?_⟩
  have hH : Tendsto (fun i => H (πN n) (G i)) atTop (𝓝 (H (πN n) F)) := by
    unfold H
    refine tendsto_integral_of_dominated_convergence B hmeas hB hbound ?_
    exact Eventually.of_forall fun x => (hc.tendsto (F x)).comp (hl x)
  have hreal : Tendsto (fun i => h (πN n) (G i)) atTop (𝓝 (h (πN n) F)) :=
    hH.div_const (Count n)
  simpa only [entropy, hfin, hh, if_true, Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto _).comp hreal

theorem positive_approximation {n : ℕ} {F : Field n} (hd : Density (πN n) F)
    (hh : FiniteH (πN n) F) (hm : MemLp F 2 (πN n)) :
    ∃ G : ℕ → Field n,
      (∀ i, Density (πN n) (G i) ∧ FiniteH (πN n) (G i) ∧ MemLp (G i) 2 (πN n) ∧ awayZero (G i)) ∧
      Tendsto (fun i => eLpNorm (G i - F) 1 (πN n)) atTop (𝓝 0) ∧
      Tendsto (fun i => entropy (G i)) atTop (𝓝 (entropy F)) := by
  letI := gas_probability n
  let G : ℕ → Field n := fun i x => (1 - level i) * F x + level i
  have hl : Tendsto level atTop (𝓝 0) :=
    level_tendsto.mono_right nhdsWithin_le_nhds
  have hmeas (i : ℕ) : Measurable (G i) := by
    dsimp only [G]
    exact (measurable_const.mul hd.meas).add measurable_const
  have hrange (i : ℕ) :
      ∀ᵐ x ∂πN n, level i ≤ G i x ∧ G i x ≤ F x + 1 := by
    filter_upwards [hd.nonneg] with x hx
    exact positive_mix_bounds i hx
  have hpos (i : ℕ) :
      ∀ᵐ x ∂πN n, 0 < G i x ∧ G i x ≤ F x + 1 := by
    filter_upwards [hrange i] with x hx
    exact ⟨lt_of_lt_of_le (level_range i).1 hx.1, hx.2⟩
  have hpoint (x : Gas n) : Tendsto (fun i => G i x) atTop (𝓝 (F x)) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    simpa only [G, sub_zero, one_mul, add_zero] using
      (((hone.sub hl).mul_const (F x)).add hl)
  obtain ⟨hfin, hent⟩ :=
    positive_entropy_convergence hh hm hmeas hpos hpoint
  have hden (i : ℕ) : Density (πN n) (G i) := by
    refine ⟨hmeas i, ?_, ?_⟩
    · filter_upwards [hpos i] with x hx
      exact hx.1.le
    · change (∫ x, (1 - level i) * F x + level i ∂πN n) = 1
      rw [integral_add ((density_integrable hd).const_mul (1 - level i))
        (integrable_const (level i)), integral_const_mul, hd.mass, integral_const]
      simp [Measure.real]
  have hmem (i : ℕ) : MemLp (G i) 2 (πN n) :=
    (hm.const_smul (1 - level i)).add (memLp_const (level i))
  have haway (i : ℕ) : awayZero (G i) := by
    refine ⟨level i, (level_range i).1, ?_⟩
    filter_upwards [hrange i] with x hx
    exact hx.1
  refine ⟨G, fun i => ⟨hden i, hfin i, hmem i, haway i⟩, ?_, hent⟩
  let u : Field n := fun x => 1 - F x
  have hu : Integrable u (πN n) :=
    (integrable_const (1 : ℝ)).sub (density_integrable hd)
  have heq (i : ℕ) : G i - F = level i • u := by
    funext x
    change (1 - level i) * F x + level i - F x = level i * (1 - F x)
    ring
  simp only [heq]
  exact positive_scaled_L1 hu hl

end Landau
