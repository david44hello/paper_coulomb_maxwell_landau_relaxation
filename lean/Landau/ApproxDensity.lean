-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.AdjointDecay
public import Landau.NormalDensity
public import Landau.EtaBasic

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

/-- Entropy density of a truncated and normalized value, bounded by that of the value. -/
private lemma trunc_entropy_bound {t c c0 N : ℝ} (ht : 0 ≤ t) (hN : 1 ≤ N)
    (hc0 : 0 < c0) (hc : c0 ≤ c) (hc1 : c ≤ 1) :
    |min t N / c * Real.log (min t N / c)| ≤
      (|t * Real.log t| + t * (-Real.log c0)) / c0 := by
  have hcp : 0 < c := lt_of_lt_of_le hc0 hc
  have hs0 : 0 ≤ min t N := le_min ht (by linarith)
  have hst : min t N ≤ t := min_le_left _ _
  have hsl : |min t N * Real.log (min t N)| ≤ |t * Real.log t| := by
    rcases le_total t N with hh | hh
    · rw [min_eq_left hh]
    · have hN0 : 0 ≤ N := by linarith
      have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
      have hlogt : 0 ≤ Real.log t := Real.log_nonneg (hN.trans hh)
      rw [min_eq_right hh, abs_of_nonneg (mul_nonneg hN0 hlogN),
        abs_of_nonneg (mul_nonneg ht hlogt)]
      exact mul_le_mul hh (Real.log_le_log (by linarith) hh) hlogN ht
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min t N := ⟨_, rfl⟩
  rw [← hs] at hs0 hst hsl ⊢
  have hid : s / c * Real.log (s / c) =
      (s * Real.log s + s * (-Real.log c)) / c := by
    rcases eq_or_lt_of_le hs0 with hz | hz
    · have hz' : s = 0 := hz.symm
      simp [hz']
    · rw [Real.log_div hz.ne' hcp.ne']
      ring
  have hlc : Real.log c0 ≤ Real.log c := Real.log_le_log hc0 hc
  have hlc1 : Real.log c ≤ 0 := Real.log_nonpos hcp.le hc1
  have hneg : 0 ≤ -Real.log c := by linarith
  have hsecond : |s * (-Real.log c)| ≤ t * (-Real.log c0) := by
    rw [abs_of_nonneg (mul_nonneg hs0 hneg)]
    exact mul_le_mul hst (by linarith) hneg ht
  have hnum : |s * Real.log s + s * (-Real.log c)| ≤
      |t * Real.log t| + t * (-Real.log c0) :=
    (abs_add_le _ _).trans (add_le_add hsl hsecond)
  have hB : 0 ≤ |t * Real.log t| + t * (-Real.log c0) := (abs_nonneg _).trans hnum
  rw [hid, abs_div, abs_of_pos hcp]
  exact (div_le_div_of_nonneg_right hnum hcp.le).trans
    (div_le_div_of_nonneg_left hB hc0 hc)

private lemma trunc_tendsto (t : ℝ) :
    Tendsto (fun i : ℕ => min t ((i : ℝ) + 1)) atTop (𝓝 t) := by
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have hev : (fun _ : ℕ => t) =ᶠ[atTop] (fun i : ℕ => min t ((i : ℝ) + 1)) := by
    filter_upwards [eventually_ge_atTop N] with i hi
    have hi' : (N : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    exact (min_eq_left (by linarith)).symm
  exact Tendsto.congr' hev tendsto_const_nhds

private lemma l1_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u : Ω → ℝ}
    (hu : AEStronglyMeasurable u μ) :
    eLpNorm u 1 μ = ∫⁻ x, ENNReal.ofReal ‖u x‖ ∂μ := by
  have h1 : eLpNorm u 1 μ = ∫⁻ x, ‖u x‖ₑ ∂μ := by
    first
      | exact eLpNorm_one_eq_lintegral_eNorm hu
      | exact eLpNorm_one_eq_lintegral_enorm hu
      | exact eLpNorm_one_eq_lintegral_enorm
  rw [h1]
  exact lintegral_congr fun x => (ofReal_norm (u x)).symm

/-- Truncation at height i + 1 followed by normalization, on any probability space. -/
theorem truncated_approx {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (hd : Density μ F) (hh : FiniteH μ F) :
    ∃ (G : ℕ → Ω → ℝ) (c : ℕ → ℝ),
      (∀ i x, G i x = min (F x) ((i : ℝ) + 1) / c i) ∧
      (∀ i, 0 < c i) ∧ (∀ i, c 0 ≤ c i) ∧ (∀ i, c i ≤ 1) ∧ Tendsto c atTop (𝓝 1) ∧
      (∀ i, Density μ (G i) ∧ FiniteH μ (G i) ∧ MemLp (G i) 2 μ) ∧
      Tendsto (fun i => eLpNorm (G i - F) 1 μ) atTop (𝓝 0) ∧
      Tendsto (fun i => H μ (G i)) atTop (𝓝 (H μ F)) := by
  have hF : Integrable F μ := density_integrable hd
  have hh' : Integrable (fun x => F x * Real.log (F x)) μ := hh
  have hN : ∀ i : ℕ, (1 : ℝ) ≤ (i : ℝ) + 1 := by
    intro i
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    linarith
  have hTm : ∀ i : ℕ, Measurable (fun x => min (F x) ((i : ℝ) + 1)) :=
    fun i => hd.meas.min measurable_const
  have hT0 : ∀ i : ℕ, ∀ᵐ x ∂μ, 0 ≤ min (F x) ((i : ℝ) + 1) := by
    intro i
    filter_upwards [hd.nonneg] with x hx
    exact le_min hx (zero_le_one.trans (hN i))
  have hTb : ∀ i : ℕ, ∀ᵐ x ∂μ, ‖min (F x) ((i : ℝ) + 1)‖ ≤ F x := by
    intro i
    filter_upwards [hT0 i] with x h0
    exact (Real.norm_of_nonneg h0).le.trans (min_le_left _ _)
  have hTi : ∀ i : ℕ, Integrable (fun x => min (F x) ((i : ℝ) + 1)) μ :=
    fun i => hF.mono' (hTm i).aestronglyMeasurable (hTb i)
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ i : ℕ, c i = ∫ x, min (F x) ((i : ℝ) + 1) ∂μ :=
    ⟨fun i => ∫ x, min (F x) ((i : ℝ) + 1) ∂μ, fun _ => rfl⟩
  have hcpos : ∀ i, 0 < c i := by
    intro i
    have hnn : (0 : Ω → ℝ) ≤ᵐ[μ] (fun x => min (F x) ((i : ℝ) + 1)) := hT0 i
    rw [hc i]
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) ?_
    intro h0
    have h1 : (fun x => min (F x) ((i : ℝ) + 1)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnn (hTi i)).1 h0.symm
    have h2 : F =ᵐ[μ] (fun _ => (0 : ℝ)) := by
      filter_upwards [h1] with x hx
      have hx' : min (F x) ((i : ℝ) + 1) = 0 := hx
      have hi : (0 : ℝ) < (i : ℝ) + 1 := lt_of_lt_of_le one_pos (hN i)
      rcases min_choice (F x) ((i : ℝ) + 1) with h | h
      · exact h.symm.trans hx'
      · exact absurd (h.symm.trans hx') hi.ne'
    have h3 : ∫ x, F x ∂μ = 0 := by
      rw [integral_congr_ae h2]
      simp
    exact zero_ne_one (h3.symm.trans hd.mass)
  have hcle : ∀ i, c i ≤ 1 := by
    intro i
    have h1 : ∫ x, min (F x) ((i : ℝ) + 1) ∂μ ≤ ∫ x, F x ∂μ :=
      integral_mono_ae (hTi i) hF (ae_of_all _ fun x => min_le_left _ _)
    exact (hc i).le.trans (h1.trans hd.mass.le)
  have hc0 : ∀ i, c 0 ≤ c i := by
    intro i
    have hi : ((0 : ℕ) : ℝ) + 1 ≤ (i : ℝ) + 1 :=
      add_le_add (Nat.cast_le.2 (Nat.zero_le i)) le_rfl
    have h1 : ∫ x, min (F x) (((0 : ℕ) : ℝ) + 1) ∂μ ≤
        ∫ x, min (F x) ((i : ℝ) + 1) ∂μ :=
      integral_mono_ae (hTi 0) (hTi i) (ae_of_all _ fun x =>
        le_min (min_le_left _ _) ((min_le_right _ _).trans hi))
    exact (hc 0).le.trans (h1.trans (hc i).symm.le)
  have hclim : Tendsto c atTop (𝓝 1) := by
    have h1 : Tendsto (fun i : ℕ => ∫ x, min (F x) ((i : ℝ) + 1) ∂μ) atTop
        (𝓝 (∫ x, F x ∂μ)) :=
      tendsto_integral_of_dominated_convergence F
        (fun i => (hTm i).aestronglyMeasurable) hF hTb
        (ae_of_all _ fun x => trunc_tendsto (F x))
    rw [hd.mass] at h1
    exact h1.congr fun i => (hc i).symm
  have hGm : ∀ i : ℕ, Measurable (fun x => min (F x) ((i : ℝ) + 1) / c i) :=
    fun i => (hTm i).div_const _
  have hG0 : ∀ i : ℕ, ∀ᵐ x ∂μ, 0 ≤ min (F x) ((i : ℝ) + 1) / c i := by
    intro i
    filter_upwards [hT0 i] with x h0
    exact div_nonneg h0 (hcpos i).le
  have hGlim : ∀ x, Tendsto (fun i : ℕ => min (F x) ((i : ℝ) + 1) / c i) atTop
      (𝓝 (F x)) := by
    intro x
    have h1 : Tendsto (fun i : ℕ => min (F x) ((i : ℝ) + 1) / c i) atTop
        (𝓝 (F x / 1)) := (trunc_tendsto (F x)).div hclim one_ne_zero
    rwa [div_one] at h1
  refine ⟨fun i x => min (F x) ((i : ℝ) + 1) / c i, c, fun _ _ => rfl,
    hcpos, hc0, hcle, hclim, fun i => ?_, ?_, ?_⟩
  · have hb : ∀ᵐ x ∂μ, min (F x) ((i : ℝ) + 1) / c i ≤ ((i : ℝ) + 1) / c i :=
      ae_of_all _ fun x => div_le_div_of_nonneg_right (min_le_right _ _) (hcpos i).le
    have hmass : ∫ x, min (F x) ((i : ℝ) + 1) / c i ∂μ = 1 := by
      rw [integral_div, ← hc i]
      exact div_self (hcpos i).ne'
    have hD : Density μ (fun x => min (F x) ((i : ℝ) + 1) / c i) :=
      ⟨hGm i, hG0 i, hmass⟩
    have hbd : ∀ᵐ x ∂μ, ‖min (F x) ((i : ℝ) + 1) / c i‖ ≤ ((i : ℝ) + 1) / c i := by
      filter_upwards [hG0 i, hb] with x h0 h1
      exact (Real.norm_of_nonneg h0).le.trans h1
    exact ⟨hD, finite_of_bdd hD ⟨((i : ℝ) + 1) / c i, hb⟩,
      MemLp.of_bound (hGm i).aestronglyMeasurable (((i : ℝ) + 1) / c i) hbd⟩
  · have hbd : ∀ i : ℕ, ∀ᵐ x ∂μ,
        ‖min (F x) ((i : ℝ) + 1) / c i‖ ≤ F x / c 0 := by
      intro i
      filter_upwards [hd.nonneg, hG0 i] with x hx h0
      exact (Real.norm_of_nonneg h0).le.trans
        ((div_le_div_of_nonneg_right (min_le_left _ _) (hcpos i).le).trans
          (div_le_div_of_nonneg_left hx (hcpos 0) (hc0 i)))
    have key : Tendsto (fun i : ℕ => ∫⁻ x,
        ENNReal.ofReal ‖min (F x) ((i : ℝ) + 1) / c i - F x‖ ∂μ) atTop (𝓝 0) :=
      tendsto_lintegral_norm_of_dominated_convergence
        (F := fun (i : ℕ) x => min (F x) ((i : ℝ) + 1) / c i) (f := F)
        (bound := fun x => F x / c 0)
        (fun i => (hGm i).aestronglyMeasurable)
        (hF.div_const (c 0)).hasFiniteIntegral hbd (ae_of_all _ hGlim)
    refine key.congr fun i => ?_
    have hsub : Measurable (fun x => min (F x) ((i : ℝ) + 1) / c i - F x) :=
      (hGm i).sub hd.meas
    have he := l1_eq (μ := μ) (u := fun x => min (F x) ((i : ℝ) + 1) / c i - F x)
      hsub.aestronglyMeasurable
    exact he.symm
  · have hm : ∀ i : ℕ, Measurable (fun x => min (F x) ((i : ℝ) + 1) / c i *
        Real.log (min (F x) ((i : ℝ) + 1) / c i)) :=
      fun i => (hGm i).mul (Real.measurable_log.comp (hGm i))
    have hsum : Integrable (fun x => |F x * Real.log (F x)| +
        F x * (-Real.log (c 0))) μ :=
      hh'.abs.add (hF.mul_const (-Real.log (c 0)))
    have hint : Integrable (fun x => (|F x * Real.log (F x)| +
        F x * (-Real.log (c 0))) / c 0) μ := hsum.div_const (c 0)
    have hbd : ∀ i : ℕ, ∀ᵐ x ∂μ,
        ‖min (F x) ((i : ℝ) + 1) / c i * Real.log (min (F x) ((i : ℝ) + 1) / c i)‖ ≤
          (|F x * Real.log (F x)| + F x * (-Real.log (c 0))) / c 0 := by
      intro i
      filter_upwards [hd.nonneg] with x hx
      exact (Real.norm_eq_abs _).le.trans
        (trunc_entropy_bound hx (hN i) (hcpos 0) (hc0 i) (hcle i))
    have hlim : ∀ x, Tendsto (fun i : ℕ => min (F x) ((i : ℝ) + 1) / c i *
        Real.log (min (F x) ((i : ℝ) + 1) / c i)) atTop
        (𝓝 (F x * Real.log (F x))) :=
      fun x => (Real.continuous_mul_log.tendsto (F x)).comp (hGlim x)
    have key : Tendsto (fun i : ℕ => ∫ x, min (F x) ((i : ℝ) + 1) / c i *
        Real.log (min (F x) ((i : ℝ) + 1) / c i) ∂μ) atTop
        (𝓝 (∫ x, F x * Real.log (F x) ∂μ)) :=
      tendsto_integral_of_dominated_convergence
        (fun x => (|F x * Real.log (F x)| + F x * (-Real.log (c 0))) / c 0)
        (fun i => (hm i).aestronglyMeasurable) hint hbd (ae_of_all _ hlim)
    exact key

private lemma entropy_of_finite {n : ℕ} {u : Field n} (hu : FiniteH (πN n) u) :
    entropy u = ENNReal.ofReal (H (πN n) u / Count n) := by
  unfold entropy
  exact if_pos hu

theorem bounded_approximation {n : ℕ} {F : Field n} (hd : Density (πN n) F)
    (hh : FiniteH (πN n) F) :
    ∃ G : ℕ → Field n,
      (∀ i, Density (πN n) (G i) ∧ FiniteH (πN n) (G i) ∧ MemLp (G i) 2 (πN n)) ∧
      Tendsto (fun i => eLpNorm (G i - F) 1 (πN n)) atTop (𝓝 0) ∧
      Tendsto (fun i => entropy (G i)) atTop (𝓝 (entropy F)) := by
  haveI : IsProbabilityMeasure (πN n) := gas_probability n
  obtain ⟨G, _, _, _, _, _, _, hG, hL, hE⟩ := truncated_approx hd hh
  refine ⟨G, hG, hL, ?_⟩
  have hlim : Tendsto (fun i => ENNReal.ofReal (H (πN n) (G i) / Count n)) atTop
      (𝓝 (ENNReal.ofReal (H (πN n) F / Count n))) :=
    ENNReal.tendsto_ofReal (hE.div_const (Count n))
  rw [entropy_of_finite hh]
  exact hlim.congr fun i => (entropy_of_finite (hG i).2.1).symm

end Landau
