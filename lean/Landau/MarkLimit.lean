-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Landau.MarkSmooth
public import Landau.EtaBasic

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped ENNReal Matrix BigOperators

namespace Landau

open scoped ContDiff

private theorem markFatou_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : ℕ → Ω → ℝ} {v : Ω → ℝ} {b : ℕ → ℝ} {c : ℝ}
    (hu : ∀ k, Integrable (u k) μ)
    (hu0 : ∀ k, ∀ᵐ x ∂μ, 0 ≤ u k x)
    (hv : Integrable v μ) (hv0 : ∀ᵐ x ∂μ, 0 ≤ v x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    (hb : ∀ k, (∫ x, u k x ∂μ) ≤ b k)
    (hc : Tendsto b atTop (𝓝 c)) :
    (∫ x, v x ∂μ) ≤ c := by
  have hc0 : 0 ≤ c := by
    apply ge_of_tendsto hc
    exact Eventually.of_forall fun k =>
      (integral_nonneg_of_ae (hu0 k)).trans (hb k)
  let w : ℕ → Ω → ℝ≥0∞ := fun k x => ENNReal.ofReal (u k x)
  have hw (k : ℕ) : AEMeasurable (w k) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (hu k).aestronglyMeasurable.aemeasurable
  let z : ℕ → Ω → ℝ≥0∞ := fun k => (hw k).mk (w k)
  have hz (k : ℕ) : Measurable (z k) := (hw k).measurable_mk
  have heq (k : ℕ) : w k =ᵐ[μ] z k := (hw k).ae_eq_mk
  have hall : ∀ᵐ x ∂μ, ∀ k, w k x = z k x :=
    ae_all_iff.mpr heq
  have hzi (k : ℕ) : (∫⁻ x, z k x ∂μ) ≤ ENNReal.ofReal (b k) := by
    calc
      (∫⁻ x, z k x ∂μ) = ∫⁻ x, w k x ∂μ :=
        lintegral_congr_ae (heq k).symm
      _ = ENNReal.ofReal (∫ x, u k x ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (hu k) (hu0 k)).symm
      _ ≤ ENNReal.ofReal (b k) := ENNReal.ofReal_le_ofReal (hb k)
  have hc' : Tendsto (fun k => ENNReal.ofReal (b k)) atTop
      (𝓝 (ENNReal.ofReal c)) :=
    (ENNReal.continuous_ofReal.tendsto c).comp hc
  apply (ENNReal.ofReal_le_ofReal_iff hc0).mp
  calc
    ENNReal.ofReal (∫ x, v x ∂μ) = ∫⁻ x, ENNReal.ofReal (v x) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hv hv0
    _ = ∫⁻ x, liminf (fun k => z k x) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hlim, hall] with x hx hex
      have hwx : Tendsto (fun k => w k x) atTop (𝓝 (ENNReal.ofReal (v x))) :=
        (ENNReal.continuous_ofReal.tendsto (v x)).comp hx
      have hzx : Tendsto (fun k => z k x) atTop (𝓝 (ENNReal.ofReal (v x))) :=
        hwx.congr' (Eventually.of_forall fun k => hex k)
      exact hzx.liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ x, z k x ∂μ) atTop := by
      apply lintegral_liminf_le
      exact hz
    _ ≤ liminf (fun k => ENNReal.ofReal (b k)) atTop :=
      liminf_le_liminf (Eventually.of_forall hzi)
    _ = ENNReal.ofReal c := hc'.liminf_eq

private theorem markFatou_sum {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (g : ι → Ω → ℝ)
    (hg : ∀ i, Integrable (g i) μ) (s : Finset ι) :
    Integrable (fun x => ∑ i ∈ s, (g i x + 1)) μ ∧
    (∫ x, ∑ i ∈ s, (g i x + 1) ∂μ) =
      ∑ i ∈ s, ((∫ x, g i x ∂μ) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨integrable_const _, by simp⟩
  | @insert i s hi ih =>
    have hone : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const _
    have hi' : Integrable (fun x => g i x + 1) μ := (hg i).add hone
    have hone' : (∫ _ : Ω, (1 : ℝ) ∂μ) = 1 := by simp
    simp only [Finset.sum_insert hi]
    refine ⟨hi'.add ih.1, ?_⟩
    rw [integral_add hi' ih.1, integral_add (hg i) hone, hone', ih.2]

private def markFatouFn {Ω ι : Type} [Fintype ι]
    (p : ι → Ω → ℝ) (t : Ω → ℝ) (B : ℝ) (a : Ω → ℝ) (x : Ω) : ℝ :=
  (∑ i, (a x * p i x * log (a x * p i x) + 1)) +
    (B * a x - t x * a x)

private theorem markFatou_data {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (p : ι → Ω → ℝ) (t : Ω → ℝ) (B : ℝ)
    (ht : ∀ᵐ x ∂μ, t x ≤ B) (hp : ∀ i, ∀ᵐ x ∂μ, 0 ≤ p i x)
    {a : Ω → ℝ} (ha : Density μ a)
    (h1 : (∀ i, FiniteH μ (fun x => a x * p i x)) ∧
      Integrable (fun x => t x * a x) μ) :
    Integrable (markFatouFn p t B a) μ ∧
    (∀ᵐ x ∂μ, 0 ≤ markFatouFn p t B a x) ∧
    (∫ x, markFatouFn p t B a x ∂μ) =
      (∑ i, H μ (fun x => a x * p i x)) + (Fintype.card ι : ℝ) +
        (B - ∫ x, t x * a x ∂μ) := by
  classical
  let g : ι → Ω → ℝ := fun i x => a x * p i x * log (a x * p i x)
  have hg (i : ι) : Integrable (g i) μ := h1.1 i
  have hs := markFatou_sum g hg Finset.univ
  have hB : Integrable (fun x => B * a x) μ :=
    (density_integrable ha).const_mul B
  have hr : Integrable (fun x => B * a x - t x * a x) μ :=
    hB.sub h1.2
  have hpa : ∀ᵐ x ∂μ, ∀ i, 0 ≤ p i x := ae_all_iff.mpr hp
  refine ⟨hs.1.add hr, ?_, ?_⟩
  · filter_upwards [ha.nonneg, ht, hpa] with x hx htx hpx
    unfold markFatouFn
    refine add_nonneg (Finset.sum_nonneg fun i _ => ?_)
      (sub_nonneg.mpr (mul_le_mul_of_nonneg_right htx hx))
    have hy := mul_nonneg hx (hpx i)
    have he := eta_nonnegative hy
    unfold eta at he
    linarith only [hy, he]
  · have hsum : (∫ x, ∑ i, (g i x + 1) ∂μ) =
        (∑ i, H μ (fun x => a x * p i x)) + (Fintype.card ι : ℝ) := by
      rw [hs.2, Finset.sum_add_distrib]
      simp [g, H]
    change (∫ x, (∑ i, (g i x + 1)) + (B * a x - t x * a x) ∂μ) = _
    rw [integral_add hs.1 hr, hsum, integral_sub hB h1.2,
      integral_const_mul, ha.mass, mul_one]

private theorem markFatou_tendsto {Ω ι : Type} [Fintype ι]
    (p : ι → Ω → ℝ) (t : Ω → ℝ) (B : ℝ)
    (q : ℕ → Ω → ℝ) (f : Ω → ℝ) (x : Ω)
    (hx : Tendsto (fun k => q k x) atTop (𝓝 (f x))) :
    Tendsto (fun k => markFatouFn p t B (q k) x) atTop
      (𝓝 (markFatouFn p t B f x)) := by
  classical
  have hterm (i : ι) :
      Tendsto (fun k => q k x * p i x * log (q k x * p i x) + 1) atTop
        (𝓝 (f x * p i x * log (f x * p i x) + 1)) := by
    have hm : Tendsto (fun k => q k x * p i x) atTop (𝓝 (f x * p i x)) :=
      hx.mul tendsto_const_nhds
    exact ((Real.continuous_mul_log.tendsto (f x * p i x)).comp hm).add
      tendsto_const_nhds
  have hsum (s : Finset ι) :
      Tendsto (fun k => ∑ i ∈ s, (q k x * p i x * log (q k x * p i x) + 1))
        atTop (𝓝 (∑ i ∈ s, (f x * p i x * log (f x * p i x) + 1))) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hterm i).add ih
  have hB : Tendsto (fun k => B * q k x) atTop (𝓝 (B * f x)) :=
    tendsto_const_nhds.mul hx
  have ht : Tendsto (fun k => t x * q k x) atTop (𝓝 (t x * f x)) :=
    tendsto_const_nhds.mul hx
  exact (hsum Finset.univ).add (hB.sub ht)

theorem finite_sum_fatou {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (q : ℕ → Ω → ℝ) (f : Ω → ℝ)
    (hq : ∀ k, Density μ (q k)) (hf : Density μ f)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun k => q k x) atTop (𝓝 (f x)))
    (p : ι → Ω → ℝ) (t : Ω → ℝ) (B : ℝ) (ht : ∀ᵐ x ∂μ, t x ≤ B)
    (hp : ∀ i, ∀ᵐ x ∂μ, 0 ≤ p i x)
    (h1 : ∀ a, (a = f ∨ ∃ k, a = q k) →
      (∀ i, FiniteH μ (fun x => a x * p i x)) ∧ Integrable (fun x => t x * a x) μ)
    (d : ℕ → ℝ) (D : ℝ) (hd : Tendsto d atTop (𝓝 D))
    (hb : ∀ k, ∑ i, H μ (fun x => q k x * p i x) ≤ d k + ∫ x, t x * q k x ∂μ) :
    ∑ i, H μ (fun x => f x * p i x) ≤ D + ∫ x, t x * f x ∂μ := by
  classical
  have hq' (k : ℕ) :=
    markFatou_data p t B ht hp (hq k) (h1 (q k) (Or.inr ⟨k, rfl⟩))
  have hf' := markFatou_data p t B ht hp hf (h1 f (Or.inl rfl))
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun k => markFatouFn p t B (q k) x)
      atTop (𝓝 (markFatouFn p t B f x)) := by
    filter_upwards [lim] with x hx
    exact markFatou_tendsto p t B q f x hx
  have hbound (k : ℕ) :
      (∫ x, markFatouFn p t B (q k) x ∂μ) ≤
        d k + (Fintype.card ι : ℝ) + B := by
    rw [(hq' k).2.2]
    linarith only [hb k]
  have hd' : Tendsto (fun k => d k + (Fintype.card ι : ℝ) + B) atTop
      (𝓝 (D + (Fintype.card ι : ℝ) + B)) :=
    (hd.add tendsto_const_nhds).add tendsto_const_nhds
  have h := markFatou_bound
    (u := fun k => markFatouFn p t B (q k))
    (v := markFatouFn p t B f)
    (b := fun k => d k + (Fintype.card ι : ℝ) + B)
    (fun k => (hq' k).1) (fun k => (hq' k).2.1)
    hf'.1 hf'.2.1 hlim hbound hd'
  rw [hf'.2.2] at h
  linarith only [h]

end Landau
